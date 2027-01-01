#!/usr/bin/env python3
"""
The generator's own suite: each case is a way a class could be wrong, and the tool must say so.

  refusals   a boundary that leaks, or C++ with no exact meaning here: prooc.py exits 2
  red        the class changed so that what is owed is false, or the model wrong; or the proof
             made to cheat, as a proof file nobody trusts might: prove.sh fails, at the step named

Usage: LEAN=/path/to/lean python3 prover/test_prooc.py     (seen red 2026-11-18; about 3 minutes)
Its cases run at once, as many at a time as the machine has cores (run_cases; TEST_JOBS=1: one at a time).
ONLY=GROUP: a group's cases alone (the list at the end); CASE="WORD...": only the cases named with a word;
WORD... after the file's name: only the red cases named with one. A group or a word that names nothing is refused (exit 2).
"""
import contextlib
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import treefile   # noqa: E402  (the fakes of a tree, frames_cases)
import testkeys   # noqa: E402  (each case's verdict keyed, run_cases)
# Each case runs in a copy of this directory without its build/; the prelude and the compiled audit
# are made once, here, and every copy's prove.sh starts with them (prove.sh, PROVER_CACHE).
os.environ.setdefault("PROVER_CACHE", os.path.join(HERE, "build", "cache"))
LEAN = os.environ.get("LEAN", "lean")
failures = []


def check(name, ok, more=""):
    print("%-78s %s" % (name, "ok" if ok else "FAIL " + more))
    if not ok:
        failures.append(name)


INV = "  bool invariant() const { return true; }"


def gauge(fields="private:\n  uint32_t level;\n  uint32_t limit;", extra="", ctor="level = 0; limit = 1;", inv=INV):
    return """#pragma once
#include <cstdint>
class Gauge {
public:
  Gauge() { %s }
  uint32_t get() const { return level; }
%s
%s
%s
};
""" % (ctor, inv, extra, fields)


REFUSED = [
    ("a public field", gauge(fields="public:\n  uint32_t level;\n  uint32_t limit;"), "not private"),
    ("a protected field", gauge(fields="protected:\n  uint32_t level;\n  uint32_t limit;"), "not private"),
    ("a friend", gauge(extra="  friend class Other;"), "friend"),
    ("a method that returns a pointer to a field", gauge(extra="  uint32_t *where() { return &level; }"), "not one the model knows"),
    ("a method that returns a reference to a field", gauge(extra="  uint32_t &where() { return level; }"), "not one the model knows"),
    ("a pointer parameter that is not to bytes", gauge(extra="  void from(const uint32_t *p, unsigned long n) { level = 0; }"), "not to const bytes"),
    ("a pointer to bytes with no length after it", gauge(extra="  void from(const unsigned char *p) { level = 0; }"), "with their number"),
    ("a pointer to bytes that may be written", gauge(extra="  void from(unsigned char *p, unsigned long n) { level = 0; }"), "not to const bytes"),
    ("a view's length assigned", gauge(extra="  void from(const unsigned char *p, unsigned long n) { n = 0; level = 0; }"), "an assignment to a view's length"),
    ("signed bytes read as they are", gauge(extra="  void from(const char *p, unsigned long n) { if (n > 0) level = p[0]; }"), "the type 'char' is not one the model knows"),
    ("a view's pointer moved", gauge(extra="  void from(const unsigned char *p, unsigned long n) { const unsigned char *q = p + 1; if (n > 1) level = q[0]; }"), "made once from a view's own pointer"),
    ("the address of a field, used", gauge(extra="  uint32_t odd() { return *(&level); }"), "operator"),
    ("a base class", "#pragma once\n#include <cstdint>\nclass B { public: B() noexcept {} bool invariant() const { return true; } };\nclass D : public B { public: D() { x = 0; } private: uint32_t x; };\n", "base class"),
    ("a global beside the class", gauge() + "uint32_t shared;\n", "at file scope"),
    ("a field the constructor does not assign", gauge(ctor="level = 0;"), "does not assign limit"),
    ("a field read in the constructor", gauge(ctor="level = 0; limit = level;"), "read in the constructor"),
    ("a local with no first value", gauge(extra="  uint32_t f() { uint32_t x; return x; }"), "no first value"),
    ("signed arithmetic", gauge(extra="  uint32_t f(uint8_t a) { return a + 1; }"), "can overflow"),
    ("a signed field", gauge(fields="private:\n  uint32_t level;\n  int limit;"), "signed field"),
    ("a do-while", gauge(extra="  void f() { do { level = level - 1; } while (level > 0); }"), "not in the spike's subset"),
    ("a for with a part left out", gauge(extra="  void f() { for (; level > 0;) level = level - 1; }"), "a part left out"),
    ("a shift by a signed amount", gauge(extra="  uint32_t f(uint8_t n) { return level << n; }"), "a shift by a signed amount"),
    ("a shift in the invariant by an amount that is not a literal", gauge(inv="  bool invariant() const { return (level >> limit) == 0; }"), "a shift in the invariant"),
    ("a parameter named otherwise where the method is defined (its body's b, the declaration's a)",
     "#pragma once\n#include <cstdint>\nclass Gauge {\npublic:\n  Gauge() noexcept : level( 0 ) {}\n"
     "  uint32_t f( uint32_t a, uint32_t b ) const noexcept;\n  bool invariant() const { return true; }\nprivate:\n  uint32_t level;\n};\n"
     "inline uint32_t Gauge::f( uint32_t b, uint32_t a ) const noexcept { return a - b + level; }\n",
     "named otherwise where it is defined"),
    ("a memset of a field by the sizeof of a parameter of its spelling",
     "#pragma once\n#include <cstdint>\n#include <cstring>\nclass Gauge {\npublic:\n  Gauge() noexcept { memset( pad, 0, sizeof( pad ) ); }\n"
     "  void f( uint32_t pad ) noexcept { memset( this->pad, 1, sizeof( pad ) ); }\n  bool invariant() const { return true; }\n"
     "private:\n  uint8_t pad[8];\n};\n",
     "a memset that is not memset( FIELD, BYTE, sizeof( FIELD ) )"),
    ("a local named as the model names a namespace of its own (Prooc): Lean would read Prooc.div as its field",
     "#pragma once\n#include <cstdint>\nclass Gauge {\npublic:\n  Gauge() noexcept : level( 1 ) {}\n"
     "  uint32_t f( uint32_t a ) const noexcept { uint32_t Prooc = level; return a / Prooc; }\n"
     "  bool invariant() const { return level > 0; }\nprivate:\n  uint32_t level;\n};\n",
     "as the model names something of its own"),
    ("a name declared twice in one method", gauge(extra="  uint32_t f() { uint32_t x = 1; if (level > 0) { uint32_t x = 2; return x; } return x; }"), "declared twice"),
    ("a view kept in a field", "#pragma once\n#include <cstdint>\n#include \"Bytes.hpp\"\nclass A { public: A() : kept(0, 0) { n = 0; }\n  void f(Bytes d) { n = d.size(); }\nprivate: uint64_t n; Bytes kept; };\n", "not one the model knows"),
    ("a view handed to something else", "#pragma once\n#include <cstdint>\n#include \"Bytes.hpp\"\nuint64_t other(Bytes d);\nclass A { public: A() { n = 0; }\n  void f(Bytes d) { n = other(d); }\nprivate: uint64_t n; };\n", "at file scope"),
    ("a call to a method written later", gauge(extra="  uint32_t f() { return later(); }\n  uint32_t later() const { return level; }"), "not written before this method"),
    ("a call inside an expression to a method that changes the object", gauge(extra="  uint32_t bump() { level = level + 1; return level; }\n  uint32_t f() { return bump() + 1; }"), "make the call a statement"),
    ("a parameter of another class, changed", "#pragma once\n#include <cstdint>\nclass P { public: P() noexcept { v = 0; } void bump() noexcept { v = v + 1; } bool invariant() const { return true; } private: uint32_t v; };\nclass A { public: A() { n = 0; } void f(P p) { p.bump(); n = 0; } bool invariant() const { return true; } private: uint32_t n; };\n", "call expr"),
    ("a parameter of a type that is no class read here", "#pragma once\n#include <cstdint>\nstruct S { int x; };\nclass A { public: A() { n = 0; } void f(S s) { n = 0; } bool invariant() const { return true; } private: uint32_t n; };\n", "at file scope"),
    ("a static member that is not const", gauge(extra="  static uint32_t shared;"), "state outside the object"),
    ("a memset of part of an array", "#pragma once\n#include <cstdint>\n#include <cstring>\nclass A { public: A() { v[0] = 0; v[1] = 0; }\n  void f() { memset(v, 0, 4); }\n  bool invariant() const { return true; }\nprivate: uint32_t v[2]; };\n", "memset( FIELD, BYTE, sizeof( FIELD ) )"),
    ("a virtual method", gauge(extra="  virtual void f() { level = 0; }"), "virtual"),
    ("a mutable field", gauge(fields="private:\n  mutable uint32_t level;\n  uint32_t limit;"), "mutable"),
    ("a signed division", gauge(extra="  uint32_t f(uint8_t a) { return a / 2; }"), "'/' on signed numbers"),
    ("a class that does not say its invariant", gauge(inv=""), "no `bool invariant() const`"),
    ("an invariant that is not const", gauge(inv="  bool invariant() { return true; }"), "the invariant is"),
    ("an invariant that does more than return a condition", gauge(inv="  bool invariant() const { if (level > 0) return true; return false; }"), "one `return`"),
    ("an invariant that names an element outside the array", "#pragma once\n#include <cstdint>\nclass A { public: A() { v[0] = 0; v[1] = 0; }\n  bool invariant() const { return v[2] == 0; }\nprivate: uint32_t v[2]; };\n", "inside the array"),
    ("a precondition that reads an array", "#pragma once\n#include <cstdint>\nclass A { public: A() { v[0] = 0; v[1] = 0; }\n  uint32_t f(uint32_t i) const pre( v[i] == 0 ) { return i; }\n  bool invariant() const { return true; }\nprivate: uint32_t v[2]; };\n", "an element by a number inside the array"),
    ("a constructor's precondition that reads a field (it is not yet given a value)", "#pragma once\n#include <cstdint>\nclass A { public: A( uint32_t n ) pre( n < v ) { v = n; }\n  bool invariant() const { return true; }\nprivate: uint32_t v; };\n", "constructor"),
    ("the generator's own name for a precondition, written in the class", gauge(extra="  void f() { prooc_pre( level == 0 ); }"), "the generator's own"),
    ("a class template that compares its type's values other than by <=", "#pragma once\ntemplate <typename T, T A, T B> class G { public: G( T n ) : v( n ) {}\n\n  bool invariant() const { return A < v; }\nprivate: T v; };\n", "compared by `<=`, and no other way"),
    ("a class template that adds two of its type's values", "#pragma once\ntemplate <typename T, T A, T B> class G { public: G( T n ) : v( n ) {}\n  T twice() const { return v + v; }\n  bool invariant() const { return A <= v; }\nprivate: T v; };\n", "'<dependent type>' is not one the model knows"),
    ("a class template with a loop", "#pragma once\ntemplate <typename T, T A, T B> class G { public: G( T n ) : v( n ) {}\n  void f() { while ( A <= v ) { } }\n  bool invariant() const { return true; }\nprivate: T v; };\n", "a loop in a class template"),
    ("a class template of two types", "#pragma once\ntemplate <typename T, typename U> class G { public: G( T n ) : v( n ) {}\n  bool invariant() const { return true; }\nprivate: T v; };\n", "not of one type and values of that type"),
    ("v4: a proved method that is not a way in calls a _checked one", gauge(extra="  void set_checked( uint32_t n ) { if ( n <= limit ) { level = n; } }\n  void fill() { set_checked( limit ); }"), "which is not a `_checked` way in"),
    ("v4: a proved method that is not a way in takes a _checked value", "#pragma once\n#include <cstdint>\nclass N_checked { public: N_checked( uint32_t n ) : v( n ) {}\n  uint32_t number() const { return v; }\n  bool invariant() const { return true; }\nprivate: uint32_t v; };\nclass A { public: A() : v( 0 ) {}\n  void set( N_checked n ) { v = n.number(); }\n  bool invariant() const { return true; }\nprivate: uint32_t v; };\n", "which is not a `_checked` way in"),
    ("STRONG_CHECK (REQUIREMENTS_v5 has none)", gauge(extra="  void set_checked( uint32_t n ) { STRONG_CHECK( n <= limit, 0 ); level = n; }").replace("#pragma once\n", "#pragma once\n#define STRONG_CHECK( c, f ) __builtin_assume( c )\n", 1), "`__builtin_assume`, a name reserved"),
    # (since 2026-12-18 refused earlier, by the identifier's list: accepted.py)
    ("a thrown value made of the state: what is thrown is not read", "#pragma once\n#include <cstdint>\n#include <stdexcept>\n#include <string>\nclass A { public: A() { n = 0; }\n  void f() { if ( n > 0 ) throw std::length_error( std::to_string( n ) ); }\n  bool invariant() const { return true; }\nprivate: uint32_t n; };\n", "a thrown value made of more than literals"),
    ("a throw of a number", "#pragma once\n#include <cstdint>\nclass A { public: A() { n = 0; }\n  void f() { if ( n > 0 ) throw 1; }\n  bool invariant() const { return true; }\nprivate: uint32_t n; };\n", "not of a value of a class"),
    ("a call of a method that may end the process (a call of one that may throw is read since 2026-12-04: sample/thrown)", "#pragma once\n#include <cstdint>\n#include <cstdlib>\nclass A { public: A() { n = 0; }\n  void f() { if ( n > 0 ) abort(); }\n  void g() { f(); }\n  bool invariant() const { return true; }\nprivate: uint32_t n; };\n", "which may end the process"),
    ("an assert, here compiled away (NDEBUG): refused as every assert is (QUEUE 103)", "#pragma once\n#define NDEBUG\n#include <cassert>\n#include <cstdint>\nclass A { public: A() { n = 0; }\n  uint32_t f() { assert( n == 0 ); return n; }\n  bool invariant() const { return true; }\nprivate: uint32_t n; };\n", "an assert (<cassert>'s macro)"),
    ("an assert by another name: a macro of the file's around it (QUEUE 103)", "#pragma once\n#include <cassert>\n#include <cstdint>\n#define CHECK( c ) assert( c )\nclass A { public: A() { n = 0; }\n  uint32_t f() { CHECK( n == 0 ); return n; }\n  bool invariant() const { return true; }\nprivate: uint32_t n; };\n", "an assert (<cassert>'s macro)"),
    ("an end of the process given the state", "#pragma once\n#include <cstdint>\n#include <cstdlib>\nclass A { public: A() { n = 0; }\n  void f() { if ( n > 0 ) exit( n ); }\n  bool invariant() const { return true; }\nprivate: uint32_t n; };\n", "given more than literals"),
    ("a call of the system's that is not just before an end", "#pragma once\n#include <cstdint>\n#include <cstdio>\nclass A { public: A() { n = 0; }\n  void f() { fprintf( stderr, \"no\\n\" ); n = 1; }\n  bool invariant() const { return true; }\nprivate: uint32_t n; };\n", "not in the spike's subset"),
    ("a product of two signed numbers (not yet: only + and - are read)", "#pragma once\n#include <cstdint>\nclass A { public: A() { n = 0; }\n  uint32_t f( uint32_t m ) { int x = m; int y = x * 2; n = (uint32_t)y; return n; }\n  bool invariant() const { return true; }\nprivate: uint32_t n; };\n", "can overflow"),
    ("a memcpy within one array: its places may overlap", "#pragma once\n#include <cstdint>\n#include <cstring>\nclass A { public: A() : b(), c() {}\n  void f() { memcpy( b + 1, b, 4 ); }\n  bool invariant() const { return true; }\nprivate: unsigned char b[8]; char c[4]; };\n", "within one array"),
    ("a memcpy into a view", "#pragma once\n#include <cstdint>\n#include <cstring>\nclass A { public: A() : b(), c() {}\n  void f( const unsigned char* p, uint64_t n ) { memcpy( (void*)p, b, 4 ); }\n  bool invariant() const { return true; }\nprivate: unsigned char b[8]; char c[4]; };\n", "not one of this class's arrays of bytes"),
    ("an element of a char array used as a number (its bytes are only copied)", "#pragma once\n#include <cstdint>\n#include <cstring>\nclass A { public: A() : b(), c() {}\n  void f() { c[0] = 1; }\n  bool invariant() const { return true; }\nprivate: unsigned char b[8]; char c[4]; };\n", "the type 'char' is not one the model knows"),
    ("a constructor that tests what it is given and does other than throw", "#pragma once\n#include <cstdint>\nclass A { public: A( uint32_t n ) { if ( n > 3 ) { v = 1; } v = n; }\n  bool invariant() const { return true; }\nprivate: uint32_t v; };\n", "test what it is given and throw"),
    ("two constructors whose parameters have one name", "#pragma once\n#include <cstdint>\nclass A { public: A( uint32_t n ) { v = n; }\n  A( uint64_t n ) { v = 0; }\n  bool invariant() const { return true; }\nprivate: uint32_t v; };\n", "name them apart"),
    ("a loop over neighbours in the invariant with no bound on its count before it", "#pragma once\n#include <cstdint>\nclass A { public: A() : v(), n( 0 ) {}\n  bool invariant() const {\n    for ( uint32_t i = 1; i < n; i++ ) if ( !( v[i - 1] < v[i] ) ) return false;\n    return true; }\nprivate: uint32_t v[4]; uint32_t n; };\n", "it could read outside the array"),
    ("a loop in the invariant that is not over neighbours", "#pragma once\n#include <cstdint>\nclass A { public: A() : v(), n( 0 ) {}\n  bool invariant() const {\n    if ( !( n <= 4 ) ) return false;\n    for ( uint32_t i = 1; i < n; i++ ) if ( !( v[i] < v[i - 1] ) ) return false;\n    return true; }\nprivate: uint32_t v[4]; uint32_t n; };\n", "this loop is not one"),
    ("a loop over neighbours bounded by other than the array's length", "#pragma once\n#include <cstdint>\nclass A { public: A() : v(), n( 0 ) {}\n  bool invariant() const {\n    if ( !( n <= 5 ) ) return false;\n    for ( uint32_t i = 1; i < n; i++ ) if ( !( v[i - 1] < v[i] ) ) return false;\n    return true; }\nprivate: uint32_t v[4]; uint32_t n; };\n", "it could read outside the array"),
    ("a statement in the invariant that is neither a condition nor a loop over neighbours", "#pragma once\n#include <cstdint>\nclass A { public: A() : v(), n( 0 ) {}\n  bool invariant() const {\n    if ( n > 4 ) return false;\n    return true; }\nprivate: uint32_t v[4]; uint32_t n; };\n", "one `return`"),
    ("a signed index", "#pragma once\n#include <cstdint>\nclass A { public: A() { v[0] = 0; v[1] = 0; }\n  uint32_t at(uint8_t i) const { return v[i & 1]; }\n  bool invariant() const { return true; }\nprivate: uint32_t v[2]; };\n", "signed type"),
]



# The ABI is a borrow (since 2026-12-13): a `const T&`, a `T&` and a written window are lent for one
# call, used by their own names only, and kept by no one. Each way of keeping or reaching one
# otherwise is refused, saying why (docs/STRONG_DOMAINS.md, "The ABI is a borrow").
def lender(extra, fields="private:\n  uint32_t level;"):
    return ('#pragma once\n#include <cstdint>\n#include "%s"\nclass Gauge {\npublic:\n  Gauge() noexcept { level = 0; }\n'
            '  bool invariant() const { return true; }\n%s\n%s\n};\n' % (os.path.join(HERE, "trusted", "subarray.h"), extra, fields))


REFUSED += [
    ("a lent reference kept in a field", lender("  void keep( uint32_t& x ) noexcept { x = 0; }",
                                                "private:\n  uint32_t level;\n  uint32_t& kept = level;"),
     "a field with a default initializer"),     # (earlier since item 71's review: the field's `= level` refused first)
    ("a lent reference given back", lender("  uint32_t& back( uint32_t& x ) noexcept { return x; }"), "nothing keeps or gives back a reference"),
    ("a lent reference named again by a local reference", lender("  void again( uint32_t& x ) noexcept { uint32_t& y = x; y = 1; }"),
     "nothing keeps or gives back a reference"),
    ("a lent reference captured by a lambda", lender("  void cap( uint32_t& x ) noexcept { auto g = [&x]() { return x; }; level = g(); }"),
     "a lambda: what it captures by reference could outlive the call"),
    ("a const reference written through a const_cast", lender("  void cast( const uint32_t& x ) noexcept { const_cast<uint32_t&>( x ) = 1; }"),
     "a const_cast"),
    ("a lent reference cast to a reference of another type", lender("  void rc( uint32_t& x ) noexcept { level = reinterpret_cast<uint64_t&>( x ); }"),
     "cast to a pointer or a reference"),
    ("the address of a lent reference", lender("  void addr( uint32_t& x ) noexcept { uint32_t* p = &x; *p = 1; }"),
     "the address of 'x', which is lent for this call"),
    ("a parameter by &&", lender("  void mv( uint32_t&& x ) noexcept { level = x; }"), "a parameter by `&&`"),
    ("a window by T&", lender("  void w( Strong::subarray<unsigned char*>& to ) noexcept { to.set( 0, 1 ); }"), "a window by `T&`"),
    ("a window lent for writing, put into itself", lender("  void w( Strong::subarray<unsigned char*> to ) noexcept { if ( to.size() > 2 ) to.put( 1, to.sub( 0, 1 ) ); }"),
     "a window put into itself"),
    ("a window lent for writing, given back", lender("  Strong::subarray<unsigned char*> k( Strong::subarray<unsigned char*> to ) noexcept { return to; }"),
     "a method that gives back a window that may be written"),     # (earlier since 2026-12-18: the Fable review of 2cf947c, finding 8)
    ("a method lent a number for writing, called inside an expression (not yet: a call of one of the class's own, as "
     "a statement of its own, is written back since 2026-12-13)",
     lender("  bool inc( uint32_t& x ) noexcept { x = x + 1; return true; }\n  void two() noexcept { uint32_t y = 0; bool b = inc( y ); level = y; }"),
     "from proved code (not yet: the write back at a proved caller)"),
    # A method that calls itself (since 2026-12-13, QUEUE item 55 part 1; sample/qs/quick.h): read where
    # its model can say it, refused elsewhere, saying why.
    ("a method that calls itself in a loop (not yet)",
     lender("  void rr( uint32_t n ) noexcept { for ( uint32_t i = 0; i < n; i++ ) rr( i ); }"), "by itself in a loop"),
    ("two methods that call each other",
     lender("  void a( uint32_t n ) noexcept { if ( n > 0 ) b( n - 1 ); }\n  void b( uint32_t n ) noexcept { if ( n > 0 ) a( n - 1 ); }"),
     "not written before this method (and is not this method calling itself)"),
    # A part of a window lent for writing, lent on for writing (since 2026-12-13): the call is handed nothing else of it.
    ("a part of a window lent for writing, and the window, handed to one call",
     lender("  void t( Strong::subarray<unsigned char*> a, Strong::subarray<unsigned char*> b ) noexcept { if ( a.size() > 0 && b.size() > 0 ) a.set( 0, b.at( 0 ) ); }\n"
            "  void u( Strong::subarray<unsigned char*> to ) noexcept { if ( to.size() > 1 ) t( to.sub( 0, 1 ), to ); }"),
     "handed one name twice"),
    ("two parts of one window lent for writing, handed to one call (not yet: that they do not overlap is not proved)",
     lender("  void t( Strong::subarray<unsigned char*> a, Strong::subarray<unsigned char*> b ) noexcept { if ( a.size() > 0 && b.size() > 0 ) a.set( 0, b.at( 0 ) ); }\n"
            "  void u( Strong::subarray<unsigned char*> to ) noexcept { if ( to.size() > 1 ) t( to.sub( 0, 1 ), to.sub( 1, 1 ) ); }"),
     "handed one name twice"),
    ("a part of a window lent for writing, kept in a local",
     lender("  void u( Strong::subarray<unsigned char*> to ) noexcept { if ( to.size() > 1 ) { Strong::subarray<unsigned char*> s = to.sub( 0, 1 ); s.set( 0, 1 ); } }"),
     "kept in a local"),
    ("a call handed one name twice, both lent for writing",
     lender("  void t( uint32_t& x, uint32_t& y ) noexcept { x = 1; y = 2; }\n  void u() noexcept { uint32_t z = 0; t( z, z ); level = z; }"),
     "handed one name twice"),
    # post( permutation( w ) ) (REQUIREMENTS_v10, *post*): of a window lent for writing, and nothing else yet.
    ("a post other than permutation (not yet)",
     lender("  void p( Strong::subarray<unsigned char*> w ) noexcept post( w.size() > 0 ) { if ( w.size() > 0 ) w.set( 0, 1 ); }"),
     "a post that is not `post( permutation( w ) )`"),
    ("a post of a window not lent for writing",
     lender("  void p( Strong::subarray<const unsigned char*> w ) noexcept post( permutation( w ) ) { level = w.size() > 0 ? 1 : 0; }"),
     "not a window this is lent for writing"),
    ("a call lent a field for writing",
     lender("  void t( uint32_t& x ) noexcept { x = 1; }\n  void u() noexcept { t( level ); }"),
     "lent for writing what is not a name of a parameter or a local"),
    # (a method's `T&` of a value of a proved class is read since 2026-12-30, REQ19/DOM-5: sample/lent/pull.h; a constructor's is not yet)
    ("a T& of a value of a proved class, lent to a constructor (not yet)",
     "#pragma once\n#include <cstdint>\nclass P { public: P() noexcept { v = 0; } void bump() noexcept { v = v + 1; } bool invariant() const { return true; } private: uint32_t v; };\n"
     "class Gauge { public: Gauge( P& p, uint32_t k ) noexcept { n = k; } bool invariant() const { return true; } private: uint32_t n; };\n",
     "a constructor's parameter that is a reference to a value of another class (not yet)"),
]

def closed(holder, base="class D { public: virtual ~D() = default; virtual uint32_t n() const noexcept { return 0; } };\n"
                          "class E final : public D { public: uint32_t n() const noexcept override { return 1; } };\n"):
    """A class Gauge that holds a value of a closed set (D, E) and text, by the shape of
    sample/closed/tags.h (docs/QUEUE.md item 45, gap k)."""
    return "#pragma once\n#include <cstdint>\n#include <memory>\n#include <string>\n#include <vector>\n" + base + holder


CLOSED_OK = ("class Gauge { public: Gauge() noexcept : d( std::make_shared<const E>() ), t() {}\n"
             "  void f( wchar_t c ) noexcept { if ( d->n() == 1 && t.size() < 4 ) t.push_back( c ); }\n"
             "  bool invariant() const { if ( !( t.size() <= 4 ) ) return false; return true; }\n"
             "private: std::shared_ptr<const D> d; std::vector<wchar_t> t; };\n")

REFUSED += [
    ("text with no bound in the invariant", closed(CLOSED_OK.replace("if ( !( t.size() <= 4 ) ) return false; ", "")), "text with no bound"),
    ("a closed set's value that may be changed (not const)",
     closed(CLOSED_OK.replace("std::shared_ptr<const D> d;", "std::shared_ptr<D> d;").replace("make_shared<const E>", "make_shared<E>")), "const"),
    ("a closed set's value as a parameter",
     closed(CLOSED_OK.replace("  bool invariant()", "  void g( std::shared_ptr<const D> e ) noexcept { d = e; }\n  bool invariant()")), "a parameter that is a value of a closed set"),
    ("text of std::string (not yet)",
     closed(CLOSED_OK.replace("std::vector<wchar_t> t;", "std::string t;").replace("t.push_back( c )", "t.push_back( 'a' )")), "not yet"),
    ("a closed set whose base holds a field",
     closed(CLOSED_OK, base="class D { public: virtual ~D() = default; virtual uint32_t n() const noexcept { return k; } private: uint32_t k = 0; };\n"
                            "class E final : public D { public: uint32_t n() const noexcept override { return 1; } };\n"), "field"),
]

# `volatile` (docs/STRONG_DOMAINS.md, "Threads: as if single-threaded"): a read of one is an input, any
# value of its type. Each of these was read as a plain variable before (`x - x` made 0): now refused.
REFUSED += [
    ("a volatile field", gauge(fields="private:\n  volatile uint32_t level;\n  uint32_t limit;"), "`volatile`"),
    ("a volatile local", gauge(extra="  uint32_t twice() const { volatile uint32_t x = level; return x - x; }"), "`volatile`"),
    ("a volatile parameter", gauge(extra="  uint32_t gap( volatile uint32_t& x ) const { return x - x; }"), "`volatile`"),
    ("a volatile type by another name, outside the class",
     gauge(extra="  uint32_t gap( vu& x ) const { return x - x; }").replace("class Gauge {", "typedef volatile uint32_t vu;\nclass Gauge {"),
     "a volatile type"),
    # (a fresh review, 2026-12-16: a body read where it is defined, not in the class's own text, was not looked at)
    ("a volatile local in a method defined outside the class",
     "#pragma once\n#include <cstdint>\nclass Gauge { public: Gauge() noexcept { level = 0; }\n"
     "  uint32_t get() const noexcept { return level; }\n  uint32_t gap() const noexcept;\n"
     "  bool invariant() const { return true; }\nprivate: uint32_t level; };\n"
     "inline uint32_t Gauge::gap() const noexcept { volatile uint32_t x = level; return x - x; }\n",
     "`volatile`"),
    ("a volatile local in a closed set's subclass",
     closed(CLOSED_OK, base="class D { public: virtual ~D() = default; virtual uint32_t n() const noexcept { return 0; } };\n"
                            "class E final : public D { public: uint32_t n() const noexcept override { volatile uint32_t x = 1; return x - x + 1; } };\n"),
     "`volatile`"),
]


def refusals():
    for name, source, expect in REFUSED:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "Gauge.hpp")
            open(path, "w").write(source)
            shutil.copy(os.path.join(HERE, "model", "Bytes.hpp"), d)
            r = subprocess.run([sys.executable, os.path.join(HERE, "prooc.py"), path, "-o", os.path.join(d, "gen")],
                               capture_output=True, text=True,
                               env=dict(os.environ, STRONG_ABI="v4") if name.startswith("v4: ") else None)
            wrote = os.path.exists(os.path.join(d, "gen"))
            check("refused: " + name, r.returncode == 2 and expect in r.stderr and not wrote,
                  "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))


# Written by REQUIREMENTS_v4's rule (a way in that tests with STRONG_CHECK), read under STRONG_ABI=v4.
# None is left in the samples (bounded is made by v5's, the owner's B, 2026-12-04); the v4 cases are
# of edits, run with STRONG_ABI=v4 by their names ("v4: ").
V4_CLASSES = set()


def prove(edit, klass):
    """A copy of this directory with `edit(dir)` applied, then prove.sh: (exit code, output)."""
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        edit(work)
        v4 = {"STRONG_ABI": "v4"} if set(klass.split()) & V4_CLASSES else {}
        r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + klass.split(), capture_output=True, text=True,
                           env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), **v4,
                                    **getattr(edit, "env", {})))
        return r.returncode, r.stdout + r.stderr


def with_env(edit, **env):
    """`edit`, with prove.sh run under env as well (READ_ONLY=claims: the narrow check's read step)."""
    edit.env = env
    return edit


def ingress(edit):
    """As prove(), for the sample's classes about bounded numbers, then ingress.py: the rule
    between code that is proved and code that is not."""
    names = "bounded_of Tank".split()
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        # The other samples' classes are not proved here: stats, hello-laws (a strong/ of its own, since
        # 97294e3) and Latest (under strong/, since cce9152); each, left in, is code not proved under strong/.
        shutil.rmtree(os.path.join(work, "sample", "stats"))
        shutil.rmtree(os.path.join(work, "sample", "hello-laws"))
        os.remove(os.path.join(work, "sample", "strong", "latest.h"))
        edit(work)
        env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), STRONG="strong")
        env.pop("STRONG_ABI", None)
        r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + names, capture_output=True, text=True, env=env)
        if r.returncode:
            return r.returncode, r.stdout + r.stderr
        r = subprocess.run([sys.executable, os.path.join(work, "ingress.py")] + names, capture_output=True, text=True, env=env)
        return r.returncode, r.stdout + r.stderr


def replace(rel, old, new):
    def edit(work):
        path = os.path.join(work, rel)
        text = open(path).read()
        assert text.count(old) == 1, (rel, old)
        open(path, "w").write(text.replace(old, new))
    return edit


def model_wrong(work):
    """The generator made to translate a returned literal wrongly: no claim is false of the model,
    but it is not the C++."""
    replace("model.py", 'out.append(pad + self.say_return(self.expr(s.value) if s.value is not None else "()"))',
            'out.append(pad + self.say_return(("1#32" if isinstance(s.value, Lit) else self.expr(s.value)) if s.value is not None else "()"))')(work)


def recur_wrong(work):
    """The generator made to drop what a call of itself writes back into the window it was lent:
    that model is not the C++."""
    replace("model.py", 'out.append("%s%s := (← Prooc.Bytes.put %s (%s).toNat %s)" % (pad, lean_name(a.view), lean_name(a.view), at.get(i, "0#64"), f))', 'pass')(work)


def borrow_wrong(work):
    """The generator made to give back what a method was lent for writing as 0, whatever the method
    left it: nothing owed of memory is false of that model, but it is not the C++."""
    replace("model.py", 'value = "(%s)" % ", ".join([value] + [lean_name(n) for n in self.m.lent])',
            'value = "(%s)" % ", ".join([value] + [("0#64" if n == "at" else lean_name(n)) for n in self.m.lent])')(work)


OWED = """/-- Everything owed. -/
theorem owed : Gauge.Owed :=
  { new_safe, new_inv, get_safe, get_same, getLimit_safe, getLimit_same, set_safe, set_inv,
    setLimit_safe, setLimit_inv }
"""


def kernel_off(work):
    """A theorem named `owed`, of the right statement, whose proof is no proof of it, added with
    Lean's kernel told not to look. Only asking the kernel again finds it."""
    replace("proofs/GaugeProof.lean", "import GaugeOwed\n", "import GaugeOwed\nimport Lean\n")(work)
    replace("proofs/GaugeProof.lean", OWED, """open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Gauge.Proof.owed, levelParams := [], type := mkConst `Gauge.Owed, value := mkConst ``True.intro })
""")(work)


def no_allowlist(edit):
    """`edit`, with the copy's allowlist.py made to allow every proof file: what stands behind it, the
    seal, the audit, the kernel asked again, seen to refuse alone (QUEUE 78)."""
    def both(work):
        edit(work)
        open(os.path.join(work, "allowlist.py"), "w").write("import sys\nsys.exit(0)\n")
    return both


# A proof that writes a stamp into build/ by a macro of its own (QUEUE 78): what it writes would feed
# the key of a later check, and that check would not be made.
STAMP = """macro "stamp" : command => `(command| #eval (IO.FS.writeFile "build/Gauge.lean.key" "forged" : IO Unit))
stamp
namespace Gauge
"""

RED = [
    ("as it is: proved", "Gauge", lambda work: None, 0, "PROVED Gauge"),
    ("as it is: proved", "Tally", lambda work: None, 0, "PROVED Tally"),
    ("as it is: proved, a method that throws among them", "Ration", lambda work: None, 0, "PROVED Ration"),
    ("the C++ changes what was taken before it throws: the state the throw leaves breaks the invariant, and its proof fails", "Ration",
     replace("model/Ration.hpp", "    if ( n > stock ) {\n      throw std::length_error( \"not that much left\" );\n    }\n    stock = stock - n;\n    taken = taken + n;",
             "    taken = taken + n;\n    if ( n > stock ) {\n      throw std::length_error( \"not that much left\" );\n    }\n    stock = stock - n;"), 1, "RationProof.lean"),
    ("as it is: proved, a method that ends the process among them", "Fuse", lambda work: None, 0, "PROVED Fuse"),
    ("the C++ ends the process a blow later: the count passes 3 first, and the invariant's proof fails", "Fuse",
     replace("model/Fuse.hpp", "if ( blows == 3 ) {", "if ( blows == 4 ) {"), 1, "FuseProof.lean"),
    ("as it is: proved, a subtraction of two ints among them", "Frame", lambda work: None, 0, "PROVED Frame"),
    ("the C++ drops its upper bound: an n near 2^31 makes the int subtraction overflow, and the safety proof fails", "Frame",
     replace("model/Frame.hpp", "if ( n < 24 || n > 65536 ) {", "if ( n < 24 ) {"), 1, "FrameProof.lean"),
    ("as it is: proved, copies into its arrays among them", "Stamp", lambda work: None, 0, "PROVED Stamp"),
    ("the C++ sets n bytes of the head to zeros without testing that it has n: the safety proof fails", "Stamp",
     replace("model/Stamp.hpp", "    if ( n > 8 ) {\n      return false;\n    }\n    memset( head, 0, n );", "    memset( head, 0, n );"), 1, "StampProof.lean"),
    ("the C++ tests for 7 bytes where it copies 8: the copy may pass the view's end, and the safety proof fails", "Stamp",
     replace("model/Stamp.hpp", "n - at < 8", "n - at < 7"), 1, "StampProof.lean"),
    ("no proof: draft.py writes one, and the automatic proof proves every statement", "Ration",
     lambda work: os.remove(os.path.join(work, "proofs", "RationProof.lean")), 0, "PROVED Ration"),
    ("no proof: draft.py writes one, one statement is LEFT, and it is not proved", "Frame",
     lambda work: os.remove(os.path.join(work, "proofs", "FrameProof.lean")), 1, "statements LEFT by draft.py"),
    ("as it is: proved, bytes copied into a buffer of the program's own type among them", "Holder", lambda work: None, 0, "PROVED Holder"),
    ("the C++ no longer tests that there is room: the copy may pass the buffer's end, and the safety proof fails", "Holder",
     replace("sample/held/holder.h", "    if ( n > held.len() ) {\n      return false;\n    }\n", ""), 1, "HolderProof.lean"),
    ("the bytes copied into the buffer by the library's memcpy, their number perhaps 0: refused", "Holder",
     with_env(replace("sample/held/holder.h", "Strong::copy( held.data(), p, n );", "memcpy( held.data(), p, n );"), READ_ONLY="1"), 2,
     "a memcpy of a number of bytes that may be 0, from a view or with a buffer"),
    ("the buffer is made of a number that is not a constant: refused", "Holder",
     replace("sample/held/holder.h", "Holder() noexcept : held( ROOM ), kept( 0 ) {}", "Holder() noexcept : held( 2 * ROOM ), kept( 0 ) {}"), 2, "not a literal or a constant"),
    ("as it is: proved, a call of a function outside the program by its contract among them", "Gather", lambda work: None, 0, "PROVED Gather"),
    ("the C++ tells the function outside it has 64 bytes of room where it has 32: the contract is broken, and the safety proof fails", "Gather",
     replace("sample/outside/gather.h", "int n = take_in( room, 32 );", "int n = take_in( room, 64 );"), 1, "GatherProof.lean"),
    ("the contract lets the function say it wrote more than it was given room for: the invariant rests on it, and its proof fails", "Gather",
     replace("from/Gather", "outside take_in gives -1 n", "outside take_in gives -1 64"), 1, "GatherProof.lean"),
    ("a pointer handed to the function outside that its contract says nothing of: refused", "Gather",
     replace("from/Gather", "outside take_in writes out n\n", ""), 2, "its contract does not say how many bytes"),
    ("as it is: proved, two calls outside in one method, one handed a window, and a window given back; compared, each call answered by its own world", "Twice",
     lambda work: None, 0, "PROVED Twice: 10 statements; model and C++ agree"),
    ("two calls outside answered alike would be needed: an invariant that holds only if they agree fails its proof (each answers by a world of its own)", "Twice",
     lambda work: (replace("sample/outside/twice.h", "got = (uint64_t)a + (uint64_t)b;", "got = (uint64_t)a - (uint64_t)b;")(work),
                   replace("sample/outside/twice.h", "return got <= 32;", "return got == 0;")(work)), 1, "TwiceProof.lean"),
    ("a window handed to a function outside one byte longer than its array: its safety proof fails", "Twice",
     replace("sample/outside/twice.h", "( first, 16 ) )", "( first, 17 ) )"), 1, "TwiceProof.lean"),
    ("a window given back one byte longer than the array it is made of: its safety proof fails", "Twice",
     replace("sample/outside/twice.h", "w( second, 16 )", "w( second, 17 )"), 1, "TwiceProof.lean"),
    ("a call of a function outside in a loop: refused (each round would need a world of its own)", "Twice",
     replace("sample/outside/twice.h", "    int b = take_in( second, 16 );", "    int b = 0;\n    for ( uint64_t i = 0; i < 2; i++ ) {\n      b = take_in( second, 16 );\n    }"), 2, "in a loop (not yet"),
    ("as it is: proved, a method outside of what a field holds, handed windows of the class's bytes, which may throw; said not compared", "Courier",
     lambda work: None, 0, "NOT COMPARED with the C++"),
    ("a window handed outside one byte longer than the array it is made of: its safety proof fails", "Courier",
     replace("sample/outside/courier.h", "n > 32 )", "n > 33 )"), 1, "CourierProof.lean"),
    ("a window handed outside to be written, one byte longer than its array: its safety proof fails", "Courier",
     replace("sample/outside/courier.h", "( got, n - 16 )", "( got, n - 15 )"), 1, "CourierProof.lean"),
    ("a window handed outside, of a cast pointer moved a byte in: its last byte is past its array, and the safety proof fails", "Courier",
     replace("sample/outside/courier.h", "Strong::fixed<4>( key )", "Strong::fixed<4>( (const unsigned char*)key + 1 )"), 1, "CourierProof.lean"),
    ("a window handed outside made of what is not the class's: refused", "Courier",
     replace("sample/outside/courier.h", "Strong::aligned<16, const unsigned char*>( box, n ),", "Strong::aligned<16, const unsigned char*>( (const unsigned char*)\"0123456789abcdef0123456789abcdef\", n ),"),
     2, "not made of one of this class's arrays of bytes"),
    ("a window handed outside whose size its contract says nothing of: refused", "Courier",
     replace("from/Courier", "outside open reads key size\n", ""), 2, "whose contract does not say once"),
    ("a method outside called of a field its contract does not name: refused", "Courier",
     replace("from/Courier", "outside open of lock", "outside open of vault"), 2, "is called of what is not the field its contract names"),
    ("a method outside that may throw (it does not say noexcept), its contract silent on it: refused", "Courier",
     replace("from/Courier", "outside open throws\n", ""), 2, "its contract does not say so"),
    ("as it is: proved, a class read for two of its methods only, one handing an outside function what it keeps, and said not compared", "Clerk", lambda work: None, 0, "NOT COMPARED with the C++"),
    ("what the function outside keeps is not a field that holds its own state: refused", "Clerk",
     replace("sample/only/clerk.h", "return ledger_stamp( book, mark, 8 ) >= 0;", "return ledger_stamp( mark, mark, 8 ) >= 0;"), 2, "is not a field of this class that holds"),
    ("`only` names a method the class does not have: refused", "Clerk", replace("from/Clerk", "only note", "only note tally"), 2, "names what is not a method"),
    ("`only` of a class that says an invariant: refused, since every method is owed to keep it", "Clerk",
     replace("sample/only/clerk.h", "  std::string who( void ) const", "  bool invariant() const { return notes <= ROOM; }\n  std::string who( void ) const"), 2, "of a class that says an invariant"),
    ("`only` a method that gives back what the prover does not read: refused as ever", "Clerk", replace("from/Clerk", "only note", "only note who"), 2, "refused"),
    ("as it is: proved, a class whose methods are defined in a source file", "Meter", lambda work: None, 0, "PROVED Meter"),
    ("the source file's definition loses its clamp: it is what is read, and the invariant's proof fails", "Meter",
     replace("sample/split/meter.cc", "  if ( n > most - reading ) {\n    reading = most;\n  } else {\n    reading = reading + n;\n  }", "  reading = reading + n;"), 1, "MeterProof.lean"),
    ("as it is: proved, a class whose invariant counts (std::count), and an assert that rests on the counts", "Seats", lambda work: None, 0, "PROVED Seats"),
    ("as it is: proved, a class whose method hands another of its methods a view, whole and from within it", "Digits", lambda work: None, 0, "PROVED Digits"),
    ("as it is: proved, a collection whose invariant is a loop over neighbours, its laws said of its view", "Line", lambda work: None, 0, "PROVED Line"),
    ("add no longer tests that a ticket is greater than the last: the order breaks, and add's proof fails", "Line",
     replace("sample/made/line.h", "    if ( count > 0 && t <= ticket[count - 1] ) return false;\n", ""), 1, "LineProof.lean"),
    ("serve shifts the wrong way: the line is not what it held less its first, and serve's proof fails", "Line",
     replace("sample/made/line.h", "ticket[i - 1] = ticket[i];", "ticket[i] = ticket[i - 1];"), 1, "LineProof.lean"),
    ("after hands on the view less its first byte, but as long as the whole: past its end, and after's proof fails", "Digits",
     replace("sample/view/digits.h", "one( text + 1, n - 1 );", "one( text + 1, n );"), 1, "DigitsProof.lean"),
    ("first hands on the view one byte longer than it is: past its end, and first's proof fails", "Digits",
     replace("sample/view/digits.h", "    at = 0;\n    one( text, n );", "    at = 0;\n    one( text, n + 1 );"), 1, "DigitsProof.lean"),
    ("as it is: proved, a reader of a head, all of it by draft.py's second automatic proof where the first stops", "Envelope", lambda work: None, 0, "PROVED Envelope"),
    ("no proof: draft.py writes one, and its second automatic proof closes what the reader's reads below its test rest on", "Envelope",
     lambda work: os.remove(os.path.join(work, "proofs", "EnvelopeProof.lean")), 0, "PROVED Envelope"),
    ("the C++ reads a ninth byte where it tests for eight: past its end, and read's proof fails", "Envelope",
     replace("sample/view/envelope.h", "| data.at( 7 );", "| data.at( 8 );"), 1, "EnvelopeProof.lean"),
    ("no proof, and the C++ reads a ninth byte where it tests for eight: the second automatic proof does not close it either: LEFT", "Envelope",
     lambda work: (replace("sample/view/envelope.h", "| data.at( 7 );", "| data.at( 8 );")(work), os.remove(os.path.join(work, "proofs", "EnvelopeProof.lean"))), 1, "statements LEFT by draft.py"),
    ("take drops its test that the seat is free: a seat taken twice counts once, and the invariant's proof fails", "Seats",
     replace("sample/made/seats.h", "    if ( at >= 16 || sat[at] == 1 ) {", "    if ( at >= 16 ) {"), 1, "SeatsProof.lean"),
    ("take no longer moves `used`: a seat may be taken past it, and the invariant's proof fails", "Seats",
     replace("sample/made/seats.h", "    if ( used < at + 1 ) {\n      used = at + 1;\n    }\n", ""), 1, "SeatsProof.lean"),
    ("the invariant no longer says nothing is taken past `used`: full's assert is not proved never to fail", "Seats",
     replace("sample/made/seats.h", " && std::count( sat + used, sat + 16, 1 ) == 0;", ";"), 1, "SeatsProof.lean"),
    ("the invariant counts one past the array: it is never true, and the constructor's proof fails", "Seats",
     replace("sample/made/seats.h", "std::count( sat, sat + 16, 1 )", "std::count( sat, sat + 17, 1 )"), 1, "SeatsProof.lean"),
    ("the C++ loses a clamp: the invariant's proof fails", "Gauge",
     replace("model/Gauge.hpp", "if (level > value) level = value;", ""), 1, "GaugeProof.lean"),
    ("as it is: what its claims file says is proved too", "Gauge", lambda work: None, 0, "PROVED Gauge, as claims/Gauge.claims.cpp says it"),
    ("a HOLDS of the claims file says more than is so (below the limit, not at most it): it is not proved", "Gauge",
     replace("claims/Gauge.claims.cpp", "HOLDS( gauge.get() <= limit );", "HOLDS( gauge.get() < limit );"), 1, "a HOLDS of claims/Gauge.claims.cpp is not proved"),
    ("the claims file no longer says what a round hands to the next: the loop is not proved", "Gauge",
     replace("claims/Gauge.claims.cpp", "      HOLDS( gauge.getLimit() == limit ); /* (setting the level leaves the limit: the next round rests on it) */\n", ""),
     1, "a HOLDS of claims/Gauge.claims.cpp is not proved"),
    ("the claims file calls what the class has not: it does not compile", "Gauge",
     replace("claims/Gauge.claims.cpp", "gauge.setLimit( lower );", "gauge.setCeiling( lower );"), 1, "claims/Gauge.claims.cpp does not compile"),
    ("the claims file has a statement the reader does not know: refused, not guessed", "Gauge",
     replace("claims/Gauge.claims.cpp", "gauge.setLimit( lower );", "gauge.setLimit( lower ); if ( lower > 3 ) gauge.set( 3 );"), 1, "claims/Gauge.claims.cpp is not read"),
    ("the loop around no longer bounds the limit: what the loop inside rested on is gone, and it is not proved", "Gauge",
     replace("claims/Gauge.claims.cpp", "all<uint32_t>( 0, 1000 )", "all<uint32_t>()"), 1, "a HOLDS of claims/Gauge.claims.cpp is not proved"),
    ("the C++ indexes with three bits: the safety proof fails", "Tally",
     replace("model/Tally.hpp", "byte & 3", "byte & 7"), 1, "TallyProof.lean"),
    ("the C++ drops a bounds test: the safety proof fails", "Tally",
     replace("model/Tally.hpp", "if (kind >= 4) return 0;", ""), 1, "TallyProof.lean"),
    ("a proof replaced by sorry: the list refuses it before Lean runs", "Gauge",
     replace("proofs/GaugeProof.lean", "  intro me value _; simp [Gauge.set]; split <;> simp", "  sorry"), 1, "the proof says what a proof may not"),
    ("a proof replaced by sorry: the audit refuses (the allow-list, which refuses `sorry` first, made to allow it)", "Gauge",
     no_allowlist(replace("proofs/GaugeProof.lean", "  intro me value _; simp [Gauge.set]; split <;> simp", "  sorry")), 1, "the audit refused"),
    ("a claim removed: the proof of what is owed does not compile", "Gauge",
     replace("proofs/GaugeProof.lean", "theorem getLimit_safe", "theorem getLimit_safe_renamed"), 1, "a proof does not hold"),
    ("a claim proved of something weaker: the proof of what is owed does not compile", "Gauge",
     replace("proofs/GaugeProof.lean", "theorem set_safe : ∀ (me : Gauge) (value : BitVec 32), Inv me → (Gauge.set me value).isSome := by\n  intro me value _; simp [Gauge.set]; split <;> simp", "theorem set_safe : ∀ (me : Gauge), Inv me → (Gauge.set me 0#32).isSome := by\n  intro me _; simp [Gauge.set]"), 1, "a proof does not hold"),
    ("the proof takes what is owed as an axiom of their own: the audit refuses (the allow-list, which refuses `axiom` first, made to allow it)", "Gauge",
     no_allowlist(replace("proofs/GaugeProof.lean", OWED, "axiom cheat : Gauge.Owed\ntheorem owed : Gauge.Owed := cheat\n")), 1, "it rests on [Gauge.Proof.cheat]"),
    ("the proof proves a statement by compiled code, which it could have swapped: the audit refuses (the allow-list, which refuses `native_decide` first, made to allow it)", "Gauge",
     no_allowlist(replace("proofs/GaugeProof.lean", "theorem new_safe : Gauge.new.isSome := by\n  simp [Gauge.new]", "theorem new_safe : Gauge.new.isSome := by\n  native_decide")), 1, "the audit refused"),
    ("the proof's `owed` is a proof of something else: the audit refuses", "Gauge",
     replace("proofs/GaugeProof.lean", OWED, "theorem owed : True := trivial\n"), 1, "is not a proof of `Gauge.Owed`"),
    ("the proof has no `owed`: the audit refuses", "Gauge",
     replace("proofs/GaugeProof.lean", OWED, ""), 1, "the proof does not have"),
    ("the proof puts in a false proof with the kernel switched off: the kernel, asked again, refuses (the allow-list, which refuses `import Lean` and `run_cmd` first, made to allow them)", "Gauge",
     no_allowlist(kernel_off), 1, "Lean's kernel, asked again, does not accept"),
    ("the proof puts in a false proof with the kernel switched off: refused before Lean runs (QUEUE 78)", "Gauge",
     kernel_off, 1, "FAIL: Gauge: the proof says what a proof may not"),
    # Before QUEUE 78 the write went through, and "the proof changed what it is checked against" found it after.
    ("the proof writes over what is owed while it is checked: its write fails, all but its own directory read-only (the allow-list made to allow its #eval; QUEUE 78)", "Gauge",
     no_allowlist(replace("proofs/GaugeProof.lean", "namespace Gauge\n", "#eval (do IO.FS.writeFile \"build/other\" \"\"; IO.FS.rename \"build/other\" \"build/GaugeOwed.olean\" : IO Unit)\nnamespace Gauge\n")), 1, "read-only file system"),
    ("the proof writes a stamp into build/ by a macro of its own: refused before Lean runs (QUEUE 78)", "Gauge",
     replace("proofs/GaugeProof.lean", "namespace Gauge\n", STAMP), 1, "FAIL: Gauge: the proof says what a proof may not"),
    ("the proof writes a stamp into build/ by a macro of its own, the allow-list made to allow it: its write fails (QUEUE 78)", "Gauge",
     no_allowlist(replace("proofs/GaugeProof.lean", "namespace Gauge\n", STAMP)), 1, "read-only file system"),
    ("as it is: proved", "Zeros", lambda work: None, 0, "PROVED Zeros"),
    ("the C++ loop reads one byte past the view: the proof fails", "Zeros",
     replace("model/Zeros.hpp", "i < data.size()", "i <= data.size()"), 1, "ZerosProof.lean"),
    ("the C++ loop does not move on: the proof that it ends fails", "Zeros",
     replace("model/Zeros.hpp", "i = i + 1)", "i = i + 0)"), 1, "ZerosProof.lean"),
    ("as it is: proved", "Bits", lambda work: None, 0, "PROVED Bits"),
    ("the C++ shifts by up to 127 of 64 bits, which is undefined: the safety proof fails", "Bits",
     replace("model/Bits.hpp", "word >> (n & 63)", "word >> (n & 127)"), 1, "BitsProof.lean"),
    ("as it is, read from a file of another program that does not compile alone: proved", "Histogram", lambda work: None, 0, "PROVED Histogram"),
    ("a private method the public ones call indexes without its remainder: the safety proof fails", "Histogram",
     replace("sample/stats/histogram.h", "count[bin % BINS] += 1;", "count[bin] += 1;"), 1, "HistogramProof.lean"),
    ("the C++ divides by a total it has not tested: the safety proof fails", "Histogram",
     replace("sample/stats/histogram.h", "if ( total == 0 || bin >= BINS ) {", "if ( bin >= BINS ) {"), 1, "HistogramProof.lean"),
    ("the C++ resets the total and not the counts: the invariant's proof fails", "Histogram",
     replace("sample/stats/histogram.h", "    memset( count, 0, sizeof( count ) );\n", ""), 1, "HistogramProof.lean"),
    ("as it is, a function that is not a method, over a pointer and a length: proved", "frame_begins", lambda work: None, 0, "PROVED frame_begins"),
    ("the function reads its fourth byte having seen that there are three: the safety proof fails", "frame_begins",
     replace("sample/wire/frame.h", "if ( n < 4 ||", "if ( n < 3 ||"), 1, "frame_beginsProof.lean"),
    ("as it is, a method over a window (subarray): proved", "Checksum", lambda work: None, 0, "PROVED Checksum"),
    ("the method reads the byte at its length: the proof fails", "Checksum",
     replace("sample/wire/frame.h", "i < data.size(); i++", "i <= data.size(); i++"), 1, "ChecksumProof.lean"),
    ("as it is, a window's bytes copied into the class's own by copy(): proved", "Kept", lambda work: None, 0, "PROVED Kept"),
    ("the copy takes eight bytes after the first having seen eight in all: the safety proof fails", "Kept",
     replace("sample/view/kept.h", "if ( data.size() < 9 ) {\n      return 0;\n    }\n    data.copy(",
                                "if ( data.size() < 8 ) {\n      return 0;\n    }\n    data.copy("), 1, "KeptProof.lean"),
    ("a window handed on by sub() a byte further on than it was seen to reach: the safety proof fails", "Kept",
     replace("sample/view/kept.h", "take( data.sub( 1, 8 ) );", "take( data.sub( 2, 8 ) );"), 1, "KeptProof.lean"),
    ("a sub() of a sub(), a window made in passing: refused (outside the subset)", "Kept",
     replace("sample/view/kept.h", "take( data.sub( 1, 8 ) );", "take( data.sub( 1, 8 ).sub( 0, 8 ) );"),
     # Refused by window_arg's own words since 7611196 (G1), which reads a call statement C++ wraps in an
     # unexposed expression; before it, the statement fell to "not in the spike's subset".
     2, "sub() of something that is not one of this method's window parameters"),
    ("a window's copy() into what is not one of the class's arrays of bytes: refused", "Kept",
     replace("sample/view/kept.h", "data.copy( bytes, 1, 8 );", "data.copy( &got, 1, 4 );"),
     2, "not one of this class's arrays of bytes"),
    # REQUIREMENTS_v5 SHAPE-4: the ABI (public, no pre) says what it throws, and takes and gives no raw pointer
    ("REQ5/SHAPE-4: a method of the ABI says neither noexcept nor THROWS: refused", "Checksum",
     replace("sample/wire/frame.h", "uint32_t get( void ) const noexcept", "uint32_t get( void ) const"), 2, "does not say what it throws"),
    ("REQ5/SHAPE-4: a constructor of the ABI says neither noexcept nor THROWS: refused", "Checksum",
     replace("sample/wire/frame.h", "Checksum() noexcept :", "Checksum() :"), 2, "does not say what it throws"),
    ("REQ5/SHAPE-4: a method of the ABI takes a pointer and its length, not a window: refused", "Checksum",
     lambda work: (replace("sample/wire/frame.h", "void add( Strong::subarray<const unsigned char*> data ) noexcept",
                           "void add( const unsigned char* data, uint64_t len ) noexcept")(work),
                   replace("sample/wire/frame.h", "i < data.size(); i++", "i < len; i++")(work),
                   replace("sample/wire/frame.h", "sum += data.at( i );", "sum += data[i];")(work),
                   replace("sample/wire/frame.h", "bytes += data.size();", "bytes += len;")(work)), 2, "takes a raw pointer"),
    ("REQ5/SHAPE-4: a function read where it stands takes a raw pointer: said, not refused, and proved", "frame_begins",
     lambda work: None, 0, "'frame_begins' takes a raw pointer, said and not refused"),
    ("REQ5/SHAPE-4: the same function, not said to stand: its raw pointer is refused", "frame_begins",
     lambda work: open(os.path.join(work, "from", "frame_begins"), "w").write("wire/frame.h function\n"), 2, "takes a raw pointer"),
    ("REQ5/SHAPE-4: a method that gives a raw pointer, of a class not said to stand: refused", "Label",
     replace("from/Label", "stands ", "# stands "), 2, "a raw pointer: a window (subarray)"),
    ("as it is, a class and the type its methods take: both proved", "Percent Dial", lambda work: None, 0, "PROVED Dial"),
    ("the type's constructor lets 101 through: the type's own proof fails", "Percent Dial",
     replace("sample/stats/dial.h", "value( raw % 101 )", "value( raw % 102 )"), 1, "PercentProof.lean"),
    # Since Percent's laws claim "at most 100" (2026-12-14), the type's own claim is what catches it: earlier, and better.
    ("the type says less than its user needs (at most 101): caught by the type's own claim, at most 100, before its user", "Percent Dial",
     replace("sample/stats/dial.h", "return value <= MOST;", "return value <= MOST + 1;"), 1,
     "FAIL: Percent: a HOLDS of claims/Percent.claims.cpp is not proved (proofs/PercentClaimsProof.lean)"),
    ("the user's array is one short of what the type allows: its proof fails", "Percent Dial",
     replace("sample/stats/dial.h", "uint32_t seen[101];", "uint32_t seen[100];"), 1, "DialProof.lean"),
    ("as it is, preconditions: a constructor's, kept by the class that makes one; a method's, kept by a method of its own class", "Score Shelf Board", lambda work: None, 0, "PROVED Board"),
    ("a caller makes a Score of any number, where at most 100 is expected: the caller's proof fails, not Score's", "Score Board",
     replace("sample/stats/grade.h", "Score s( n % 101 );", "Score s( n );"), 1, "BoardProof.lean"),
    ("the constructor expects less than the invariant says (at most 101): Score's own proof fails", "Score",
     replace("sample/stats/grade.h", "pre( raw <= MOST )", "pre( raw <= MOST + 1 )"), 1, "ScoreProof.lean"),
    ("a method calls another without what that one expects (first asks for place 0 of none): its proof fails", "Shelf",
     replace("sample/stats/grade.h", "    if ( used == 0 )\n      return 0;\n", ""), 1, "ShelfProof.lean"),
    ("a method expects too little for what it does (a place up to the number used, not below it): its proof fails", "Shelf",
     replace("sample/stats/grade.h", "pre( i < used )", "pre( i <= used )"), 1, "ShelfProof.lean"),
    ("a method says nothing of what it expects, and reads any place: its proof fails", "Shelf",
     replace("sample/stats/grade.h", "const pre( i < used ) {", "const noexcept {"), 1, "ShelfProof.lean"),
    ("as it is, a class template, proved once of every type and bounds, and a class that takes and makes a bounded number", "bounded_of Tank", lambda work: None, 0, "PROVED Tank"),
    ("the template's constructor expects only the upper bound: the template's own proof fails", "bounded_of",
     replace("sample/strong/bounded.h", "pre( A <= raw && raw <= B )", "pre( raw <= B )"), 1, "bounded_ofProof.lean"),
    ("a class makes a bounded number of any number: that class's proof fails, not the template's", "bounded_of Tank",
     replace("sample/strong/tank.h", "Level to( n % 101 );", "Level to( n );"), 1, "TankProof.lean"),
    ("the bounds are wider than the class's array (0 to 101): its proof fails", "bounded_of Tank",
     replace("sample/strong/tank.h", "static const uint32_t FULL = 100;", "static const uint32_t FULL = 101;"), 1, "TankProof.lean"),
    ("a bound the type cannot hold (-1, of an unsigned type): the compiler refuses it", "bounded_of Tank",
     replace("sample/strong/tank.h", "bounded<0, FULL, uint32_t>", "bounded<-1, FULL, uint32_t>"), 2, "cannot be narrowed"),     # (since 2026-12-16 refused where it stands, before the compiler: earlier is fine)
    ("checked's test lets the lower bound go: the template's own proof fails", "bounded_of",
     replace("sample/strong/bounded.h", "if ( !( A <= raw && raw <= B ) ) {", "if ( !( raw <= B ) ) {"), 1, "bounded_ofProof.lean"),
    ("checked tests nothing: one is made of anything, and the template's own proof fails, so no class that takes one may rest on its bounds (a consumer's case, 2026-11-26: prover/FINDINGS.md, 2026-12-17)", "bounded_of",
     replace("sample/strong/bounded.h", "if ( !( A <= raw && raw <= B ) ) {", "if ( !( raw <= raw ) ) {"), 1, "bounded_ofProof.lean"),
    ("a class names what a class it uses brings already (out_of_bounds, of bounded_of): written once, and proved (a consumer's case, 2026-12-04: prover/FINDINGS.md, 2026-12-17)", "bounded_of Tank",
     lambda work: open(os.path.join(work, "from", "Tank"), "a").write("needs strong/bounded.h out_of_bounds\n"), 0, "PROVED Tank"),
    ("checked says nothing of what it throws: refused", "bounded_of",
     replace("sample/strong/bounded.h", "static bounded_of checked( T raw ) THROWS( out_of_bounds )", "static bounded_of checked( T raw )"), 2, "THROWS( E )"),
    ("checked makes one of what it was not given: refused", "bounded_of",
     replace("sample/strong/bounded.h", "return bounded_of( raw );", "return bounded_of( A );"), 2, "its parameters as they were given"),
    ("a proved method tests what it is given when the program runs (STRONG_CHECK): refused", "bounded_of Tank",
     lambda work: (replace("sample/strong/tank.h", '#include "strong/bounded.h"', '#include "strong/bounded.h"\n#include "strong/caller.h"')(work),
                   replace("sample/strong/tank.h", "    Level to( n % 101 );", "    STRONG_CHECK( n <= FULL, caller() );\n    Level to( n );")(work)), 2,
     "tank.h: the text read brings a __builtin_assume that is not the one the class reads where it stands, as C++ binds it there (tank.h:40"),
     # (with caller.h included, as a program that uses STRONG_CHECK does, tank.h compiles where it stands, and
     # STRONG_CHECK is refused at its own line, tank.h:40: the prelude reads it as prooc_pre, caller.h makes it
     # a test when the program runs, and the two are paired. Before 2026-12-16 it reached the reader's
     # "REQUIREMENTS_v5 has none", which a class that compiles where it stands no longer reaches: FINDINGS)
    # A claim of every instance (CLAIM_OF_EVERY), and a class over bounded_of's laws that rests on it at an
    # instance of its own (a consumer's case, 2026-12-14, its take_ends false over the laws: prover/FINDINGS.md, 2026-12-17).
    ("as it is, a class over bounded_of's laws keeps the number a bounded one of 2^62 - 1 gives: proved by the claim of every instance", "bounded_of Latest",
     lambda work: None, 0, "PROVED Latest"),
    ("bounded_of claims its range of Tank's instance alone (its claim of every instance taken out): Latest, of another, is not proved", "bounded_of Latest",
     lambda work: (replace("claims/bounded_of.claims.cpp", 'CLAIM_OF_EVERY( every_number_is_within_its_bounds, ( typename T, T A, T B ), ( uint32_t, 0, 100 ) )\n{\n  for ( Strong::bounded_of<T, A, B> b : all<Strong::bounded_of<T, A, B>>() ) {\n    HOLDS( A <= b.number() && b.number() <= B );\n  }\n}\n', "")(work), replace("proofs/bounded_ofClaimsProof.lean", "every_number_is_within_its_bounds, it_is", "it_is")(work)), 1, "LatestProof.lean"),
    ("a claim of every instance of an object at other parameters than its own (B, A): refused", "bounded_of",
     replace("claims/bounded_of.claims.cpp", "for ( Strong::bounded_of<T, A, B> b : all<Strong::bounded_of<T, A, B>>() )",
             "for ( Strong::bounded_of<T, B, A> b : all<Strong::bounded_of<T, B, A>>() )"), 1, "not of the class at the claim's own parameters"),
    ("a claim of every instance compares by `<`, which T is not known to have: refused", "bounded_of",
     replace("claims/bounded_of.claims.cpp", "HOLDS( A <= b.number() && b.number() <= B );", "HOLDS( A <= b.number() && !( B < b.number() ) );"), 1, "write it with `<=` and `!`"),
    ("a class named before the type it uses is proved: refused", "Dial", lambda work: None, 1, "which is not proved yet"),
    ("as it is, a proof of a set: two objects of one class, and a function of the set called in it", "fits Jar",
     lambda work: None, 0, "PROVED Jar, as claims/Jar.claims.cpp says it"),
    ("the set's function gives nothing where n is more than the room, which its own claim allows: the claim of the set is not proved", "fits Jar",
     replace("sample/set/fits.h", "  if ( n > room ) return room;", "  if ( n > room ) return 0;"), 1, "a HOLDS of claims/Jar.claims.cpp is not proved"),
    ("a function's own claims file says more than is so (less than the room, not at most it): it is not proved", "fits",
     replace("claims/fits.claims.cpp", "HOLDS( Jars::fits( n, room ) <= room &&", "HOLDS( Jars::fits( n, room ) < room &&"), 1, "a HOLDS of claims/fits.claims.cpp is not proved"),
    ("a const method handed a number says one more than there is room for: the claim of the set is not proved", "fits Jar",
     replace("sample/set/jar.h", "    if ( n > room ) return room;\n    return n;", "    if ( n > room ) return room + 1;\n    return n;"), 1, "a HOLDS of claims/Jar.claims.cpp is not proved"),
    ("the claims file calls a function not proved before it: refused, not guessed", "Jar",
     lambda work: None, 1, "not a file of the set nor of the prover's own"),
    ("the proof makes an object of a class not of the set: refused", "fits Jar",
     lambda work: (replace("claims/Jar.claims.cpp", '#include "forall.h"\n', '#include "forall.h"\n\nclass Other { public: void add( uint32_t ) {} uint32_t count() const { return 0; } };\n')(work),
                   replace("claims/Jar.claims.cpp", "    Jars::Jar b;\n", "    Other b;\n")(work)),
     1, "class decl `Other` at file scope"),
    ("as it is, a class that has-a two proved classes and keeps a rule that spans them: proved", "Water Tray Station",
     lambda work: None, 0, "PROVED Station"),
    ("the station tests the tank's water and not the tray's room: what the tray expects of its caller is not kept: the station is not proved", "Water Tray Station",
     replace("sample/has/station.h", "if ( water.level() < SHOT || tray.room() < DRIP ) return 0;", "if ( water.level() < SHOT ) return 0;"),
     1, "a proof does not hold (proofs/StationProof.lean)"),
    ("the tray says it has 10 ml more room than it has: add, whose precondition reads room(), breaks the tray's own invariant: caught by the tray's own proof", "Water Tray Station",
     replace("sample/has/tray.h", "uint32_t room() const noexcept { return FULL - ml; }", "uint32_t room() const noexcept { return FULL - ml + 10; }"),
     1, "a proof does not hold (proofs/TrayProof.lean)"),
    ("the station counts two shots for one: the rule that spans it and the tray is broken: the station is not proved", "Water Tray Station",
     replace("sample/has/station.h", "    shots = shots + 1;", "    shots = shots + 2;"), 1, "a proof does not hold (proofs/StationProof.lean)"),
    ("as it is, a function that makes a local value of a class and changes it by its methods: proved", "Bounds larger",
     lambda work: None, 0, "PROVED larger"),
    ("the function asks the local for its greatest before giving it a number: what greatest expects is not kept: not proved", "Bounds larger",
     replace("sample/local/bounds.h", "  bounds.add( a );\n  bounds.add( b );\n  return bounds.greatest();",
             "  if ( a == b ) {\n    return a;\n  }\n  return bounds.greatest();"),
     1, "a proof does not hold (proofs/largerProof.lean)"),
    ("the function changes the local in a loop: refused (a local is changed only in the body's own statements)", "Bounds larger",
     replace("sample/local/bounds.h", "  bounds.add( a );\n  bounds.add( b );", "  for ( uint32_t i = 0; i < 2; i++ ) bounds.add( a );\n  bounds.add( b );"),
     2, "a call that changes a local value of a class"),
    ("as it is, calls of a method that may throw: one proved never to throw, one that declares it: proved", "Pile smaller least_or_throw",
     lambda work: None, 0, "PROVED least_or_throw"),
    ("smaller gives the pile a number only when a > b, and nothing before asking otherwise: it may throw, declares nothing, and is not proved never to", "Pile smaller",
     replace("sample/thrown/pile.h", "  Pile pile;\n  pile.add( a );\n  pile.add( b );\n", "  Pile pile;\n  if ( a > b ) pile.add( a );\n"),
     1, "a proof does not hold (proofs/smallerProof.lean)"),
    ("least_or_throw's THROWS is taken out: it is owed never to throw, which is not so: not proved", "Pile least_or_throw",
     replace("sample/thrown/pile.h", "inline uint32_t least_or_throw( uint32_t a ) THROWS( std::logic_error )", "inline uint32_t least_or_throw( uint32_t a ) noexcept"),
     1, "least_or_throwProof.lean"),
    ("a throw declared in a file of options (throws least: ...), as v4 did: refused (REQUIREMENTS_v5: by THROWS, and nowhere else)", "Pile",
     replace("from/Pile", "thrown/pile.h\n", "thrown/pile.h\nthrows least: asked before any number was given\n"),
     2, "declares a throw by THROWS"),
    ("Pile::least's THROWS is taken out: it is owed never to throw, which is not so: refused (since 2026-12-17, by the compiler, -Werror=terminate, at its claims, before Lean: the claims are read before any key)", "Pile",
     replace("sample/thrown/pile.h", "  uint32_t least() const THROWS( std::logic_error )", "  uint32_t least() const noexcept"),
     1, "claims/Pile.claims.cpp does not compile"),
    ("a call that may throw, inside an expression: refused (its throw is passed on only from a statement of its own)", "Pile smaller",
     replace("sample/thrown/pile.h", "  pile.add( b );\n  return pile.least();", "  pile.add( b );\n  return pile.least() + 0;"),
     2, "where its throw is not passed on"),
    ("as it is, a whole calls its part's method that may throw, and declares the throw: proved (since 2026-12-07)", "Pile Lowest",
     lambda work: None, 0, "PROVED Lowest"),
    ("Lowest::least's THROWS is taken out: owed never to throw, which is not so: not proved (since 2026-12-07)", "Pile Lowest",
     replace("sample/thrown/lowest.h", "  uint32_t least() const THROWS( std::logic_error ) { return pile.least(); }", "  uint32_t least() const noexcept { return pile.least(); }"),
     1, "LowestProof.lean"),
    ("as it is, a claim calls a method that may throw, where a number was given: proved (since 2026-12-07)", "Pile",
     lambda work: None, 0, "PROVED Pile, as claims/Pile.claims.cpp says it"),
    ("a claim asks the least of a pile given nothing: it throws, so the claim does not hold (since 2026-12-07)", "Pile",
     replace("claims/Pile.claims.cpp", "    p.add( x );\n    HOLDS( p.least() == x );", "    HOLDS( p.least() == x );"),
     1, "a HOLDS of claims/Pile.claims.cpp is not proved"),
    # A claim makes a value of a class whose constructor takes a bool, of each bool (docs/QUEUE.md item 56, G13).
    ("as it is, a claim makes a Lamp of each bool there is: run small over both, and proved", "Lamp",
     lambda work: None, 0, "PROVED Lamp, as claims/Lamp.claims.cpp says it"),
    ("a claim says a flip leaves the lamp as made: false at both bools, so run small it fails", "Lamp",
     replace("claims/Lamp.claims.cpp", "HOLDS( lamp.on() != on );", "HOLDS( lamp.on() == on );"), 1,
     "false when run at small bounds: HOLDS( lamp.on() == on )"),
    ("a claim of every Lamp says each is off: all<Lamp>(), with no constructor of nothing, runs small over Lamp( false ) and Lamp( true ), and fails at the second", "Lamp",
     replace("claims/Lamp.claims.cpp", "CLAIM( a_flip_turns_it )\n{\n",
             "CLAIM( every_lamp_is_off )\n{\n  for ( Lamp lamp : all<Lamp>() ) {\n    HOLDS( !lamp.on() );\n  }\n}\n\nCLAIM( a_flip_turns_it )\n{\n"),
     1, "false when run at small bounds: HOLDS( !lamp.on() )"),
    ("a claim whose loop is over no value (all<uint32_t>( 1, 0 )): run small it held no HOLDS, and fails, not a quiet pass", "Lamp",
     replace("claims/Lamp.claims.cpp", "CLAIM( a_flip_turns_it )\n{\n",
             "CLAIM( over_nothing )\n{\n  for ( uint32_t n : all<uint32_t>( 1, 0 ) ) {\n    Lamp lamp( true );\n    HOLDS( lamp.on() && n == 1 );\n  }\n}\n\nCLAIM( a_flip_turns_it )\n{\n"),
     1, "CLAIM( over_nothing ) held no HOLDS when run at small bounds"),
    # A destructor that wipes, and a claim that it leaves nothing (docs/QUEUE.md item 60, G15).
    ("as it is, a destructor that wipes by Strong::wipe, and a claim that its end leaves nothing: proved", "Key",
     lambda work: None, 0, "PROVED Key, as claims/Key.claims.cpp says it"),
    ("the wipe leaves one field out: its end leaves the key's low half, so the claim is false run small", "Key",
     replace("sample/made/key.h", "    Strong::wipe( lo );\n", ""), 1,
     "false when run at small bounds: HOLDS( leaves_nothing( k ) )"),
    ("the wipe by plain stores, which a compiler may drop in a destructor: refused", "Key",
     replace("sample/made/key.h", "    Strong::wipe( hi );\n", "    hi = 0;\n"), 2,
     "a destructor that does other than wipe the class's fields by Strong::wipe"),
    ("the destructor wiping by memset, which a compiler may drop: refused", "Key",
     # (with <cstring>: key.h has none, and a memset with no declaration where the class stands is refused earlier
     # since 2026-12-19, the file paired though it does not compile there: QUEUE 128)
     lambda work: (replace("sample/made/key.h", "#include <cstdint>\n", "#include <cstdint>\n#include <cstring>\n")(work),
                   replace("sample/made/key.h", "  ~Key() { wipe(); }", "  ~Key() { memset( tag, 0, sizeof( tag ) ); }")(work)), 2,
     "a destructor that does other than wipe the class's fields by Strong::wipe"),
    ("a claim that a class whose destructor does nothing leaves nothing: refused", "Key",
     # (its proof drafted again: what was owed of the destructor is no longer)
     lambda work: (replace("sample/made/key.h", "  ~Key() { wipe(); }", "  ~Key() {}")(work), os.remove(os.path.join(work, "proofs", "KeyProof.lean"))), 1,
     "leaves_nothing( k ) of a class whose destructor does nothing"),
    # A changing call's result kept in a claim (docs/QUEUE.md item 61): `bool now = lamp.toggle();`.
    ("a toggle gives what the lamp was, not what it left (the state as before, only the result kept differs): false run small", "Lamp",
     replace("sample/made/lamp.h", "    lit = !lit;\n    return lit;", "    bool was = lit;\n    lit = !lit;\n    return was;"), 1,
     "false when run at small bounds: HOLDS( now != on )"),
    ("a changing call's result kept as another type than it gives: refused", "Lamp",
     replace("claims/Lamp.claims.cpp", "bool now = lamp.toggle();", "uint32_t now = lamp.toggle();"), 1,
     "a number of the claim's own given by other than a call of a method"),   # (since QUEUE item 69 the bool-to-number conversion hides the call: refused earlier, which is fine)
    ("a number of the claim's own given by other than a method's call: refused", "Lamp",
     replace("claims/Lamp.claims.cpp", "bool now = lamp.toggle();", "bool now = !on;"), 1,
     "a number of the claim's own given by other than a call of a method"),
    ("as it is, a function that calls a function of the set, each named with its namespaces: proved", "Bounds imp_greater greater",
     lambda work: None, 0, "PROVED greater"),
    ("the boundary's from/ file leaves out `uses imp_greater`: the function it calls is not in its text, which does not compile: refused", "Bounds imp_greater greater",
     replace("from/greater", "uses imp_greater\n", ""), 2, "use of undeclared identifier 'imp'"),     # (since 2026-12-16 refused by subject.py's own compile: earlier is fine)
    ("a function named by its spelling alone, which two functions have: refused, not guessed", "Bounds imp_greater greater",
     replace("from/greater", "function Measure::greater", "function greater"), 2, "2 definitions of a function greater"),
    ("the station is named before a part it has: refused, not guessed", "Water Station Tray",
     lambda work: None, 1, "it uses Tray, which is not proved yet"),
    ("a part is copied: refused (a part is changed by its own methods and nothing else)", "Water Tray Station",
     replace("sample/has/station.h", "  uint32_t pulled() const noexcept { return shots; }", "  uint32_t pulled() const noexcept { Tray t = tray; return t.held(); }"),
     2, "a local of a class's type that is not made by its constructor"),
    ("a part left out of the constructor's list (C++ would make it anyway): refused, it is made where it is written", "Water Tray Station",
     replace("sample/has/station.h", "Station() noexcept : water(), tray(), shots( 0 ) {}", "Station() noexcept : water(), shots( 0 ) {}"),
     2, "the constructor does not assign tray"),
    # An end as a part (since 2026-12-19, sample/porter/; a member of its ends' domain, Framed, as it reasons from their
    # models: not yet a part seen as a user sees it, REQ18/DOM-4, docs/QUEUE.md item 137): a class that has the two ends of an exchange as
    # parts and takes their steps itself, handing a part's step a term it holds by value (a parameter, or
    # what a part's const method gave back, kept in a local). Proved; its invariant broken, and each thing
    # just outside what is read, seen to fail.
    ("as it is, the porter: a class that has two ends as parts and hands their steps the terms it holds: proved", "FramedSender FramedReceiver Porter",
     lambda work: None, 0, "PROVED Porter"),
    ("the porter hands the receiver what was sent as from another address than HERE: its invariant is not kept: not proved", "FramedSender FramedReceiver Porter",
     replace("sample/porter/porter.h", "    receiver.receive( HERE, sent );", "    receiver.receive( HERE + 1, sent );"),
     1, "a proof does not hold (proofs/PorterProof.lean)"),
    ("the porter gives its user the receiver's step, from any address: what was proved of the end where alone its step was taken is not proved", "FramedSender FramedReceiver Porter",
     lambda work: (replace("sample/porter/porter.h", "  /* How many were carried",
                           "  void take( uint64_t from, const Strong::Term& got ) noexcept { receiver.receive( from, got ); }\n\n  /* How many were carried")(work),
                   os.remove(os.path.join(work, "proofs", "PorterProof.lean"))),      # (drafted again: all but the one statement)
     1, "11 of 12 statements proved by the automatic proof; LEFT: take_inv"),
    ("the porter hands a part's step a term made where it is handed: refused (not yet: the name of a parameter or a local)", "FramedSender FramedReceiver Porter",
     with_env(replace("sample/porter/porter.h", "sender.act_gives( given )", "sender.act_gives( Strong::pub( 0 ) )"), READ_ONLY="1"),
     2, "a Strong::Term handed to a part's method that is not the name of a parameter or a local of this method"),
    ("the porter hands a term to the step of an end that is no part of it (a local): refused, as before", "FramedSender FramedReceiver Porter",
     with_env(replace("sample/porter/porter.h", "    sender.act( given );", "    FramedSender other;\n    other.act( given );"), READ_ONLY="1"),
     2, "a Strong::Term handed to `act`, which is not one of term.h's functions"),
    ("the porter hands a term to the step of an end it is handed (a parameter): refused, as before", "FramedSender FramedReceiver Porter",
     with_env(replace("sample/porter/porter.h", "  /* How many were carried",
                      "  uint64_t ask( const FramedReceiver& other, const Strong::Term& got ) const noexcept { return Strong::number( other.receive_gives( 0, got ) ); }\n\n  /* How many were carried"),
              READ_ONLY="1"),
     2, "a Strong::Term handed to `receive_gives`, which is not one of term.h's functions"),
    ("the porter gives back what a part's const method gave, not kept in a local first: refused (not yet)", "FramedSender FramedReceiver Porter",
     with_env(replace("sample/porter/porter.h", "  /* How many were carried",
                      "  Strong::Term latest() const noexcept { return receiver.last(); }\n\n  /* How many were carried"), READ_ONLY="1"),
     2, "a Strong::Term that is not the name of one, nor made by term.h's functions"),
    ("the porter takes, for the term it gives, a part's step that changes the part (the plain Sender's act): refused, a step that changes a part is a statement of its own", "Sender FramedSender FramedReceiver Porter",
     with_env(lambda work: (replace("from/Porter", "uses FramedSender\n", "uses Sender\nuses FramedSender\n")(work),
                            replace("sample/porter/porter.h", '#include "frames/sender.h"\n', '#include "frames/sender.h"\n#include "exchange/sender.h"\n')(work),
                            replace("sample/porter/porter.h", "sender(), receiver(), carried( 0 )", "sender(), receiver(), carried( 0 ), plain()")(work),
                            replace("sample/porter/porter.h", "  uint64_t carried;\n", "  uint64_t carried;\n  Post::Sender plain;\n")(work),
                            replace("sample/porter/porter.h", "    sender.act( given );", "    sender.act( given );\n    Strong::Term sealed = plain.act( given );")(work)),
              READ_ONLY="1"),
     2, "a call on a part that is not to a public const method of its class"),
    ("the porter gives out a copy of an end it has: refused (a part is never copied)", "FramedSender FramedReceiver Porter",
     with_env(replace("sample/porter/porter.h", "  /* How many were carried",
                      "  FramedReceiver end() const noexcept { return receiver; }\n\n  /* How many were carried"), READ_ONLY="1"),
     2, "a return, of a value that is not read, of other than a local made to be given back"),
    ("the porter gives out a reference to an end it has: refused (nothing of a part goes out)", "FramedSender FramedReceiver Porter",
     with_env(replace("sample/porter/porter.h", "  /* How many were carried",
                      "  const FramedReceiver& end() const noexcept { return receiver; }\n\n  /* How many were carried"), READ_ONLY="1"),
     2, "a reference that is not a parameter (a field, a local, or what is given back)"),
    ("the porter hands an end it has on, to a method of its own: refused (a part is never handed on)", "FramedSender FramedReceiver Porter",
     with_env(replace("sample/porter/porter.h", "  /* How many were carried",
                      "  uint64_t next_of( const FramedReceiver& other ) const noexcept { return other.expects(); }\n\n"
                      "  uint64_t asked() const noexcept { return next_of( receiver ); }\n\n  /* How many were carried"), READ_ONLY="1"),
     2, "an argument of a class's type that is not the name of a value of that class"),
    ("the porter has an end that holds a handle of the cipher, and calls Strong::key() itself: refused (it reaches the key only through that end's steps)", "Sender FramedSender FramedReceiver Porter",
     with_env(lambda work: (replace("from/Porter", "uses FramedSender\n", "uses Sender\nuses FramedSender\n")(work),
                            replace("sample/porter/porter.h", '#include "frames/sender.h"\n', '#include "frames/sender.h"\n#include "exchange/sender.h"\n')(work),
                            replace("sample/porter/porter.h", "sender(), receiver(), carried( 0 )", "sender(), receiver(), carried( 0 ), plain()")(work),
                            replace("sample/porter/porter.h", "  uint64_t carried;\n", "  uint64_t carried;\n  Post::Sender plain;\n")(work),
                            replace("sample/porter/porter.h", "  /* How many were carried",
                                    "  Strong::Term mine() const noexcept { Strong::Term made = Strong::key(); return made; }\n\n  /* How many were carried")(work)),
              READ_ONLY="1"),
     2, "Strong::key() in a class with a part that holds a Strong::Cipher"),
    ("the porter hands a term to a part's const method that gives a number: refused (a term is handed to a part's const method only where what it gives is a term, a local's first value)", "FramedSender FramedReceiver Porter",
     with_env(lambda work: (replace("sample/frames/receiver.h", "  /* What it kept last",
                                    "  uint64_t weigh( [[maybe_unused]] const Strong::Term& got ) const noexcept { return 0; }\n\n  /* What it kept last")(work),
                            replace("sample/porter/porter.h", "  /* How many were carried",
                                    "  uint64_t weighs( const Strong::Term& got ) const noexcept { return receiver.weigh( got ); }\n\n  /* How many were carried")(work)),
              READ_ONLY="1"),
     2, "an argument that is not the parameter's own type"),
    # QUEUE 137, its first part: a class whose ABI takes a term may say laws (its law file imports the network's
    # terms; before, "gen/FramedSenderLaws.lean does not compile"). Not yet: what such laws say of a term (a claim
    # over every term), so the porter still sees its ends' models
    ("an end whose ABI takes a term says laws: its law file names the network's term, and its model keeps them", "FramedSender",
     lambda work: open(os.path.join(work, "from", "FramedSender"), "a").write("laws\n"), 0, "LAWS FramedSender: 18 laws and operations"),
    ("the C++ says a weaker invariant, level <= limit || true: still proved (the invariant is in the C++, for its reader)", "Gauge",
     replace("model/Gauge.hpp", "return level <= limit;", "return level <= limit || true;"), None, ""),
    ("the C++ says a stronger invariant than its methods keep: the invariant's proof fails", "Gauge",
     replace("model/Gauge.hpp", "return level <= limit;", "return level < limit;"), 1, "GaugeProof.lean"),
    ("as it is: proved, a constructor that tests what it is given and throws, and fills and copies its bytes", "Mark", lambda work: None, 0, "PROVED Mark"),
    # (Until 2026-12-17 the test was dropped whole and the constructor made noexcept; now the claims are
    # compiled before Lean, and that mutant is refused there first: its length unused, -Werror. So the
    # test is weakened instead, and the proof is what refuses it, as ever.)
    ("the constructor tests only that the view is not longer than 8: a shorter one, and the copy passes the view's end, and its safety proof fails", "Mark",
     replace("sample/made/mark.h", "    if ( n != 8 ) {", "    if ( n > 8 ) {"),
     1, "MarkProof.lean"),
    ("the constructor fills its head with ones: a new object breaks the invariant, and its proof fails", "Mark",
     replace("sample/made/mark.h", "memset( bytes, 0, 4 );", "memset( bytes, 1, 4 );"), 1, "MarkProof.lean"),
    ("the constructor fills 3 bytes of its head, not 4: refused, byte 3 would begin as anything", "Mark",
     replace("sample/made/mark.h", "memset( bytes, 0, 4 );", "memset( bytes, 0, 3 );"), 2, "the constructor does not assign bytes[3]"),
    ("the second constructor writes its number one byte past the end: its own safety proof fails", "Mark",
     replace("sample/made/mark.h", "bytes[11] = (unsigned char)", "bytes[12] = (unsigned char)"), 1, "MarkProof.lean"),
    ("as it is: proved, values of another class made of parts of a view, and the bytes of one copied", "Mark Keeper", lambda work: None, 0, "PROVED Keeper"),
    ("the rest is handed on as n bytes from 8, not n - 8: the part passes the view's end, and the safety proof fails", "Mark Keeper",
     replace("sample/made/keeper.h", "Mark rest( p + 8, n - 8 );", "Mark rest( p + 8, n );"), 1, "KeeperProof.lean"),
    ("the test that the message has 8 bytes is dropped: its head may pass the view's end, and the safety proof fails", "Mark Keeper",
     replace("sample/made/keeper.h", "    if ( n < 8 ) {\n      throw std::length_error( \"a message begins with 8 bytes\" );\n    }\n", ""), 1, "KeeperProof.lean"),
    ("13 bytes are copied from a mark of 12: the copy passes its array's end, and the safety proof fails", "Mark Keeper",
     replace("sample/made/keeper.h", "memcpy( kept, head.data(), 12 );", "memcpy( kept, head.data(), 13 );"), 1, "KeeperProof.lean"),
    ("as it is: proved, a number's bytes in the other order, copied in and out, constructors read under `only`", "Label", lambda work: None, 0, "PROVED Label"),
    # docs/QUEUE.md item 69: a place moved as a pointer to 4-byte numbers was read as moved that many bytes:
    # C++ writes bytes 8 to 15 of 12, and the model 2 to 9 (on b56a470 the model's proofs were checked; the
    # run under the sanitizers alone stopped it, at the overflow)
    ("a place moved by `+` as a uint32_t*, 4 bytes a step, read as 1: refused", "Label",
     replace("sample/made/label.h", "    memset( bytes, 0, 4 );\n    memcpy( bytes + 4, &big, 8 );", "    memset( bytes, 0, 12 );\n    memcpy( (uint32_t*)bytes + 2, &big, 8 );"),
     2, "in steps of other than one byte"),
    # item 69's review: a buffer's length, the one literal anywhere under its initializer, taken through a
    # narrowing cast: 300 bytes in the model, C++'s 44 (read so on b56a470); and a constant narrowed as it is made
    ("a buffer made of a literal narrowed by a cast: refused", "Holder",
     with_env(replace("sample/held/holder.h", "held( ROOM )", "held( static_cast<uint8_t>( 300 ) )"), READ_ONLY="1"),
     2, "not a literal or a constant"),
    ("a buffer made of a constant its type narrows (300 as a uint8_t, 44): refused", "Holder",
     with_env(replace("sample/held/holder.h", "static const uint64_t ROOM = 64;", "static const uint8_t ROOM = 300;"), READ_ONLY="1"),
     2, "the constant `ROOM` is made of the literal 300, and is 44 in its declared type"),
    # docs/QUEUE.md item 69: `return (const char*)(uint8_t)(uintptr_t)bytes;` was read as where bytes begin,
    # through a number that drops the address's high bytes (read so on b56a470)
    ("a pointer given back through a number, read as the array it was made of: refused", "Label",
     with_env(replace("sample/made/label.h", "const char* data() const noexcept { return bytes; }",
                      "const char* data() const noexcept { return (const char*)(uint8_t)(uintptr_t)bytes; }"), READ_ONLY="1"),
     2, "is not one the model knows"),
    # docs/QUEUE.md item 69: the play's claim, false at 1101 alone of a uint32_t and true at its first and
    # last 8, is not proved: what it owes, read with the cast, is false. Run small passes it (the ends alone:
    # item 69's seeded middle values were taken out by item 82, sampling is not a proof); a reader that
    # dropped the cast would prove it, and that is claims_conversion_cases' to refuse (QUEUE item 82 lists
    # it as a meaning gap for the tree shake's value-pinning witnesses)
    ("a claim false only between the ends of its range, a cast in it: not proved", "Key",
     replace("claims/Key.claims.cpp", "/* Whatever key it was", "CLAIM( low_byte )\n{\n  for ( uint32_t value : all<uint32_t>() ) {\n"
             "    HOLDS( static_cast<uint8_t>( value ) != 77 || value < 1000 );\n  }\n}\n\n/* Whatever key it was"),
     1, "a HOLDS of claims/Key.claims.cpp is not proved (proofs/KeyClaimsProof.lean)"),
    ("the number is read from byte 5, not 4: the copy passes the array's end, and the safety proof fails", "Label",
     replace("sample/made/label.h", "memcpy( &v, bytes + 4, 8 );", "memcpy( &v, bytes + 5, 8 );"), 1, "LabelProof.lean"),
    ("9 bytes are copied from a number of 8: the copy passes the number's end, and the safety proof fails", "Label",
     replace("sample/made/label.h", "memcpy( bytes + 4, &big, 8 );", "memcpy( bytes + 3, &big, 9 );"), 1, "LabelProof.lean"),
    ("the generator forgets to swap the bytes: the proofs pass, and the comparison with the C++ fails", "Label",
     replace("model.py", 'return "(Prooc.bswap %s)" % self.expr(e.e)', 'return "(%s)" % self.expr(e.e)'), 1, "the model and the C++ differ"),
    ("a local with no first value, not copied into next: refused", "Label",
     replace("sample/made/label.h", "    uint64_t v;\n    memcpy( &v, bytes + 4, 8 );", "    uint64_t v;\n    v = v + 0;\n    memcpy( &v, bytes + 4, 8 );"), 2, "has no first value"),
    ("as it is: proved, a value given back of a class not read, made of bytes of a view and of an array", "Mark Opener", lambda work: None, 0, "PROVED Opener"),
    ("the text is taken as n bytes from 8, not n - 8: they pass the view's end, and the safety proof fails", "Mark Opener",
     replace("sample/made/opener.h", "std::string( p + 8, n - 8 )", "std::string( p + 8, n )"), 1, "OpenerProof.lean"),
    ("17 of the 16 bytes kept may be taken: they pass the array's end, and the safety proof fails", "Mark Opener",
     replace("sample/made/opener.h", "if ( n > 16 ) {", "if ( n > 17 ) {"), 1, "OpenerProof.lean"),
    ("the text is a std::string of what p points to, to its first zero: how many bytes is not said, refused", "Mark Opener",
     replace("sample/made/opener.h", "std::string( p + 8, n - 8 )", "std::string( p + 8 )"), 2, "what a value to be given back is made of"),
    ("as it is: proved, a view whose length is a bounded number", "bounded_of Inbox", lambda work: None, 0, "PROVED Inbox"),
    # The copy is Strong::copy's (trusted/copy.h), which makes no call of memcpy of no bytes: the library's own, of a number
    # of bytes that may be 0 from a view, is undefined where the pointer is null, and the model says nothing is wrong of no
    # bytes copied (PROVED until 2026-12-19; g++ -fsanitize=undefined of keep( nullptr, Length( 0 ) ): copy_masked, below).
    ("the bytes copied by the library's memcpy, their number perhaps 0 and the view's pointer perhaps null: refused", "bounded_of Inbox",
     with_env(replace("sample/made/inbox.h", "Strong::copy( held, p, n.number() );", "memcpy( held, p, n.number() );"), READ_ONLY="1"), 2,
     "a memcpy of a number of bytes that may be 0, from a view or with a buffer"),
    ("the length's bound is 65, past the 64 places: the copy may pass the array's end, and the safety proof fails", "bounded_of Inbox",
     replace("sample/made/inbox.h", "typedef bounded<0, 64, uint64_t> Length;", "typedef bounded<0, 65, uint64_t> Length;"), 1, "InboxProof.lean"),
    ("as it is: proved, an abort of the standard library's, from the class's own file's <cstdlib>", "Latch", lambda work: None, 0, "PROVED Latch"),
    ("the test lets in a 17th slot of the 16: the write after it, resting on it, may pass the array's end, and the safety proof fails", "Latch",
     replace("sample/made/latch.h", "if ( at >= 16 ) {", "if ( at >= 17 ) {"), 1, "LatchProof.lean"),
    ("a test stronger than what follows from the method, where nothing declares that it may end: mark_never_ends is not proved", "Latch",
     replace("sample/made/latch.h", "    if ( i >= 16 ) {", "    if ( i >= 15 ) {"), 1, "LatchProof.lean"),
    ("the fourth blow ends the process, and its declaration is taken away: blow is owed never to end, which the proof does not prove", "Fuse",
     lambda work: os.remove(os.path.join(work, "declares", "Fuse")), 1, "FuseProof.lean"),
    ("a declaration that says no why: refused before anything is read", "Latch",
     replace("from/Latch", "ends see: which slot is the caller's to choose, and past the 16 the process ends", "ends see"), 1, "a declaration with no why"),
    ("a declaration that saw ends, which cannot: a declaration that says nothing is refused", "Latch",
     replace("from/Latch", "ends see:", "ends saw:"), 2, "a declaration that says nothing"),
    ("a declaration of a name the class does not have: refused", "Latch",
     replace("from/Latch", "ends see:", "ends sea:"), 2, "has no method or constructor of that name"),
    ("the generator translates wrongly: the proofs pass, and the comparison with the C++ fails", "Tally",
     model_wrong, 1, "the model and the C++ differ"),
    # The ABI is a borrow (since 2026-12-13): a number and a window lent for writing, a jar lent for reading.
    ("as it is: proved, a window and a number lent for writing", "append", lambda work: None, 0, "PROVED append"),
    ("append drops its test that the bytes fit: the put may pass the end of the window it is lent, and the safety proof fails", "append",
     replace("sample/borrow/append.h", "  if ( from.size() > to.size() - at ) return false;\n  to.put", "  to.put"), 1, "appendProof.lean"),
    ("append_number writes each digit one place to the right: the last passes the window's end, and the proof fails",
     "decimal_digits append_number", replace("sample/borrow/append.h", "to.set( at + digits - 1 - i,", "to.set( at + digits - i,"), 1,
     "append_numberProof.lean"),
    ("the generator gives back a lent number as 0, not as it was left: the proofs pass, and the comparison of what is written back fails",
     "append", borrow_wrong, 1, "the model and the C++ differ"),
    # A function that calls itself (since 2026-12-13, QUEUE item 55 part 1): quicksort on a window it is lent.
    ("as it is: proved, a function that calls itself on a window it is lent", "quick", lambda work: None, 0, "PROVED quick"),
    ("quick calls itself on the pivot's place too: a call need not be on less, it may not end, and the proof that it ends fails", "quick",
     replace("sample/qs/quick.h", "quick( w.sub( store + 1, n - store - 1 ) );", "quick( w.sub( store, n - store ) );"), 1, "quickProof.lean"),
    ("quick swaps the pivot with one past its range: the swap passes the window's end, and the proof fails", "quick",
     replace("sample/qs/quick.h", "w.swap( store, n - 1 );", "w.swap( store, n );"), 1, "quickProof.lean"),
    ("quick copies a byte where it swapped: what it gives back is not a permutation of what it was lent, and the proof of its post fails", "quick",
     replace("sample/qs/quick.h", "w.swap( i, store );", "w.set( i, w.at( store ) );"), 1, "quickProof.lean"),
    ("as it is: proved, quick's claim, of bytes the claim owns and lends it for writing", "quick", lambda work: None, 0, "PROVED quick, as"),
    ("quick's claim lends one sequence twice to one call: refused, the two windows would be one memory", "quick",
     lambda work: (replace("sample/qs/quick.h", "#include \"strong/subarray.h\"\n",
                           "#include \"strong/subarray.h\"\n\ninline void two( Strong::subarray<unsigned char*> a, Strong::subarray<unsigned char*> b ) noexcept\n"
                           "{\n  if ( a.size() > 0 && b.size() > 0 ) a.set( 0, b.at( 0 ) );\n}\n")(work),
                   replace("claims/quick.claims.cpp", "    quick( Strong::subarray<unsigned char*>( b.data(), b.size() ) );\n",
                           "    quick( Strong::subarray<unsigned char*>( b.data(), b.size() ) );\n"
                           "    two( Strong::subarray<unsigned char*>( b.data(), b.size() ), Strong::subarray<unsigned char*>( b.data(), b.size() ) );\n")(work)),
     1, "one sequence lent twice"),
    ("quick's claim says the bytes are in the other order: it is false, and fails when run small", "quick",
     replace("claims/quick.claims.cpp", "b[i] <= b[j]", "b[i] >= b[j]"), 1,
     "FAIL: quick: a HOLDS of claims/quick.claims.cpp is not proved: run at small bounds, it is false"),
    ("quick leaves its right side unsorted (still a permutation): the proofs, written of two calls, fail first", "quick",
     replace("sample/qs/quick.h", "  quick( w.sub( store + 1, n - store - 1 ) );\n", ""), 1, "quickProof.lean"),
    # (The comparison is not reached here: the proof carries the window through each call of itself,
    # so it fails first. That the comparison sees a write back dropped is append's case above.)
    ("the generator drops what a call of itself writes back: the model is not the C++, and the proof that carries the window through each call fails",
     "quick", recur_wrong, 1, "quickProof.lean"),
    ("as it is: proved, two jars lent for reading, and pour's claim of them", "fits Jar pour", lambda work: None, 0, "PROVED pour, as"),
    # Since pour is proved over Jar's laws (2026-12-14), its own proof is what catches it, before the claims run small.
    ("pour fills the second jar for all that is wanted, not what the first left: caught by its own proof, before its claim is run", "fits Jar pour",
     replace("sample/borrow/pour.h", "second.roomFor( want - a )", "second.roomFor( want )"), 1,
     "FAIL: pour: a proof does not hold (proofs/pourProof.lean)"),
    # A write through a window (queue item 45's (j)): part of one window put into another, at a proved offset and length.
    ("as it is: proved, part of one window put into another at the offset and length a Piece keeps", "Piece", lambda work: None, 0, "PROVED Piece"),
    ("Piece takes a window one byte short of a whole: a piece may end past its end, and the safety proof fails", "Piece",
     replace("sample/borrow/piece.h", "    if ( to.size() < WHOLE ) return false;", "    if ( to.size() < WHOLE - 1 ) return false;"), 1, "PieceProof.lean"),
    ("Piece puts length bytes without testing that from has them: the read may pass from's end, and the safety proof fails", "Piece",
     replace("sample/borrow/piece.h", "    if ( from.size() < length ) return false;\n", ""), 1, "PieceProof.lean"),
]


# A domain's laws (REQUIREMENTS_v11, *laws*; issue #7): hello-laws' domains, set beside the prover's own.
# max and MinMax have laws; max3 and spread are proved from them alone.
HELLO_LAWS = os.path.join(HERE, "sample", "hello-laws", "src", "strong")


def hello_laws(*edits):
    def edit(work):
        shutil.copytree(HELLO_LAWS, os.path.join(work, "sample", "src", "strong"))
        for d in ("max", "max3", "MinMax", "spread"):
            shutil.copy(os.path.join(HELLO_LAWS, d + ".from"), os.path.join(work, "from", d))
            for kind, name in (("proof.lean", "proofs/%sProof.lean"), ("claims.cpp", "claims/%s.claims.cpp"),
                               ("claims-proof.lean", "proofs/%sClaimsProof.lean")):
                if os.path.exists(os.path.join(HELLO_LAWS, "%s.%s" % (d, kind))):
                    shutil.copy(os.path.join(HELLO_LAWS, "%s.%s" % (d, kind)), os.path.join(work, name % d))
        for e in edits:
            e(work)
    return edit


def drafted(d, *edits):
    """D's claims (claims/D.claims.cpp) and their proof, as they are, with edits."""
    def edit(work):
        for e in edits:
            e(work)
    return edit


RED += [
    ("as it is: proved, max3 from max's laws alone (a function seen through its laws)", "max max3", hello_laws(), 0,
     "PROVED max3, as claims/max3.claims.cpp says it"),
    # (2026-12-30: refused earlier, by where its Lean runs and not by the audit's reading after: max is of
    # another domain, and of it only its laws are there. Before, the audit's "it imports the model of max, which has laws".)
    ("max3's proof imports max's model as well as its laws: no such file where it is proved", "max max3",
     hello_laws(replace("proofs/max3Proof.lean", "import max3Owed\n", "import max3Owed\nimport maxModel\n")), 1,
     "unknown module prefix 'maxModel'"),
    ("as it is: proved, spread from MinMax's laws alone, a claim over all<MinMax>() among them", "max MinMax spread", hello_laws(), 0,
     "PROVED spread, as claims/spread.claims.cpp says it"),
    ("a claim that a new MinMax has one: a bool method read as a condition, and its proof fails", "MinMax",
     hello_laws(replace("claims/MinMax.claims.cpp", "HOLDS( !( m.any() ) );", "HOLDS( m.any() );")), 1,
     "a HOLDS of claims/MinMax.claims.cpp is not proved"),
    ("least asked before any, on the left of ||: owed where nothing was given, where it throws, and the proof fails", "MinMax",
     hello_laws(replace("claims/MinMax.claims.cpp", "HOLDS( !m.any() || m.least() <= m.greatest() );",
                        "HOLDS( m.least() <= m.greatest() || !m.any() );")), 1,
     "a HOLDS of claims/MinMax.claims.cpp is not proved"),
    ("a loop over all<MinMax>() after an object is made: refused", "MinMax",
     hello_laws(replace("claims/MinMax.claims.cpp", "CLAIM( least_at_most_greatest )\n{\n",
                        "CLAIM( least_at_most_greatest )\n{\n  Strong::MinMax first;\n")), 1,
     "a loop over all<MinMax>() after an object is made"),
    # Claims of a class whose header says pre( condition ) bare (Water) or includes a file that is not
    # there (Score: stats/not-here.h): the claims step reads the header as the generator does, so they
    # compile and run small.
    ("Water's claims, its header saying pre(...) bare: compiled and run small", "Water", lambda work: None, 0,
     "RAN Water, claims/Water.claims.cpp at small bounds"),
    ("Score's claims, its header including a file that is not there: compiled and run small", "Score", lambda work: None, 0,
     "RAN Score, claims/Score.claims.cpp at small bounds"),
    # A part seen through its laws (REQ18/DOM-4; the owner, 2026-12-14): Station's state is of Water's and
    # Tray's states, and what it owes is written over their ABIs and compiles (the draft is reached).
    # Its proof drafted afresh leaves statements to prove, so the case ends at the draft.
    ("Station over the laws of its parts, Water and Tray: what it owes compiles, over their ABIs", "Water Tray Station",
     lambda work: os.remove(os.path.join(work, "proofs", "StationProof.lean")), 1,
     "draft: Station:"),
    # The claims language reads + - % & on one unsigned type of 32 bits or more, and claims of a class
    # template said of an instance (the owner, 2026-12-14: "yes, add arithmetic and template claims").
    # The claims as they are in claims/, with their proofs.
    ("bounded_of's claims, of its instance bounded<0, 100, uint32_t>: proved", "bounded_of",
     drafted("bounded_of"), 0, "PROVED bounded_of, as claims/bounded_of.claims.cpp says it"),
    ("Water's claims, 1000 - n among them: proved", "Water", drafted("Water"), 0, "PROVED Water, as claims/Water.claims.cpp says it"),
    ("Percent's claims, n % 101 among them: proved", "Percent", drafted("Percent"), 0, "PROVED Percent, as claims/Percent.claims.cpp says it"),
    ("Water's claim made wrong where the run small does not look (the level is never 523): its proof fails", "Water",
     drafted("Water", replace("claims/Water.claims.cpp", "HOLDS( w.level() == 1000 - n );",
                              "HOLDS( w.level() == 1000 - n && w.level() + 477 != 1000 );")), 1,
     "a HOLDS of claims/Water.claims.cpp is not proved (proofs/WaterClaimsProof.lean)"),
    ("Percent's claim made wrong, n % 100 for n % 101: false, and it fails when run small", "Percent",
     drafted("Percent", replace("claims/Percent.claims.cpp", "HOLDS( p.number() == n % 101 );", "HOLDS( p.number() == n % 100 );")), 1,
     "run at small bounds, it is false"),
    # What each operation expects of its caller is one of the laws (the owner, 2026-12-14), said by the
    # ABI: Water's `take` by its getter level(). One that reads the state any other way cannot be said.
    ("a precondition of a domain with laws that reads its state, not by a getter: its laws refused", "Water",
     replace("sample/has/water.h", "pre( n <= level() )", "pre( n <= ml )"), 1, "laws: REFUSED: Water: what `take` expects"),
    ("a precondition that calls a method that is not `return value;` alone: refused", "Water",
     replace("sample/has/water.h", "uint32_t level() const noexcept { return ml; }",
             "uint32_t level() const noexcept { uint32_t l = ml; return l; }"), 2, "in a precondition, a call of a const"),
    # A lent view in the laws (Mark's data(), the owner, 2026-12-14): Keeper copies Mark's bytes by
    # Mark's ABI, and its proof may not reach for Mark's model instead.
    # (2026-12-30: refused earlier, by where its Lean runs: Mark is of another domain, and of it only its laws are
    # there. The audit's own refusal of it, "it imports the model of Mark, which has laws", is seen in
    # audit_refuses_a_model_beside_laws, where the audit is handed such a proof outside any stage.)
    ("Keeper's proof imports Mark's model as well as its laws: no such file where it is proved", "Mark Keeper",
     replace("proofs/KeeperProof.lean", "import KeeperOwed\n", "import KeeperOwed\nimport MarkModel\n"), 1,
     "unknown module prefix 'MarkModel'"),
    # The narrow check's read step reads claims as where they are proved: Score's header includes a
    # file that is not there (stats/not-here.h), stubbed as empty in both.
    ("Score's claims read by the narrow check's read step, its header including a file that is not there", "Score",
     with_env(lambda work: None, READ_ONLY="claims"), 0, "READ Score"),
    ("as it is: proved, Inbox from the laws of bounded_of, a class template", "bounded_of Inbox",
     lambda work: os.remove(os.path.join(work, "proofs", "InboxProof.lean")), 0,
     "PROVED Inbox"),
]


# A closed set, and text with a bound (docs/QUEUE.md item 45, gap k, 2026-12-14): sample/closed/tags.h.
RED += [
    ("as it is: proved, a closed set of rules and text with a bound", "Tags", lambda work: None, 0, "PROVED Tags"),
    ("the C++ keeps a character past the bound: the text may grow past 32, and the invariant's proof fails", "Tags",
     replace("sample/closed/tags.h", "if ( d->holds() && tag.size() < MOST ) tag.push_back", "if ( d->holds() ) tag.push_back"), 1, "TagsProof.lean"),
    ("a subclass's rule holds a ']': the text may keep one, and the invariant's proof fails", "Tags",
     replace("sample/closed/tags.h", "if ( c == L']' ) return std::make_shared<const Close>();", "if ( c == L'}' ) return std::make_shared<const Close>();"),
     1, "TagsProof.lean"),
    ("the C++ reads the text's first element without testing it has one: the safety proof fails", "Tags",
     replace("sample/closed/tags.h", "if ( tag.size() > 0 && tag[0] == L'!' ) {", "if ( tag[0] == L'!' ) {"), 1, "TagsProof.lean"),
    ("the C++ reads an element of the text without testing the index: the safety proof fails", "Tags",
     replace("sample/closed/tags.h", "    if ( i < last.size() ) return last[i];", "    return last[i];"), 1, "TagsProof.lean"),
]


# The draft of an exchange (docs/QUEUE.md item 57): with its proof taken away, draft.py --exchange
# writes one, closing what an honest run accepts, the codecs' start and garbage, and the secrecy
# claims from `sent`; the rest is LEFT, and not proved.
RED += [
    ("no proof of the exchange's claims: draft.py writes one, 9 of its 17 statements closed, the rest LEFT", "Head Sender Receiver Sender_Receiver",
     lambda work: os.remove(os.path.join(work, "proofs", "Sender_ReceiverClaimsProof.lean")), 1,
     "draft: Sender_ReceiverClaims: 9 of 17 statements proved by the automatic proof"),
    # A claim loops over every term the network can make (docs/QUEUE.md item 56, G12): run small, the
    # terms it has taken apart and opened, pub( 0 ) and their pairs, so more than what was sent.
    ("a claim says every term the network knows was sent: false run small (pub( 0 ) is known, never sent)", "Head Sender Receiver Sender_Receiver",
     replace("claims/Sender_Receiver.claims.cpp", "        HOLDS( taken.last() == Strong::pub( 0 ) || has( w.given_a(), taken.last() ) );\n      }\n    }\n  }\n}\n\n/* And it works",
             "        HOLDS( taken.last() == Strong::pub( 0 ) || has( w.given_a(), taken.last() ) );\n      }\n      HOLDS( has( w.seen(), t ) );\n    }\n  }\n}\n\n/* And it works"), 1,
     "false when run at small bounds: HOLDS( has( w.seen(), t ) )"),
    ("a claim says no term the network knows, handed to the receiver, is kept: false run small (what the sender sealed is known)", "Head Sender Receiver Sender_Receiver",
     replace("claims/Sender_Receiver.claims.cpp", "        HOLDS( taken.last() == Strong::pub( 0 ) || has( w.given_a(), taken.last() ) );\n      }\n    }\n  }\n}\n\n/* And it works",
             "        HOLDS( taken.last() == Strong::pub( 0 ) );\n      }\n    }\n  }\n}\n\n/* And it works"), 1,
     "false when run at small bounds: HOLDS( taken.last() == Strong::pub( 0 ) )"),
]


# Names and loops (fresh reviews of 2026-12-15, docs/reviews/2026-12-15-fresh-review-batch-g14-g16*.md): each
# claim is false in C++ at a value run small does not take (x or r2 = 5000), and each proof below closed
# the statement the prover wrote of it before names were made apart: (kept) a kept result's name read in
# a later loop, on 0ee8235; (bounds) a loop's bounds said of what follows it, on main before f0c8d42;
# (captured) a loop variable r2 bound by a call's result r2; (twins) objects k1 and k both k11; (nested)
# an inner x read under the outer x's bounds; the last three at b725c45; (global) a `q::x` read as the
# loop's x, at 9904063 (the fresh review of this fix). Now each is not proved, or refused.
NAME_CAPTURES = [
 ("kept", """CLAIM( shadowed )
{
  for ( uint64_t a : all<uint64_t>( 0, 0 ) ) {
    Key k( a, 0 );
    uint64_t x = k.mix( 0 );
    HOLDS( x == 1 );
  }
  for ( uint64_t x : all<uint64_t>() ) {
    for ( uint64_t x3 : all<uint64_t>( 0, 0 ) ) {
      HOLDS( x3 == 0 );
      HOLDS( x < 1000 || x > 18446744073709550000ull );
    }
  }
}
""", [("shadowed_loop1", "intro a h1 h2; have : a = 0#64 := by bv_omega\n    subst this; simp [Key.new, Key.mix]"),
      ("shadowed_loop3", "intros; simp only [and_true]; constructor <;> bv_omega")]),
 ("bounds", """CLAIM( leaked )
{
  for ( uint64_t a : all<uint64_t>( 1, 0 ) ) {
    Key k( a, 0 );
    HOLDS( k.mix( 0 ) == 1 );
  }
  for ( uint64_t x : all<uint64_t>() ) {
    Key j( x, 0 );
    HOLDS( x < 1000 || x > 18446744073709550000ull );
  }
}
""", [("leaked_loop1", "intros; bv_omega"), ("leaked_loop2", "intros; bv_omega")]),
 ("captured", """CLAIM( captured )
{
  for ( uint64_t r2 : all<uint64_t>() ) {
    Key k( 1, 0 );
    HOLDS( k.mix( 0 ) == r2 || r2 < 1000 || r2 > 18446744073709550000ull );
  }
}
""", [("captured_loop1", "intro _; simp [Key.new, Key.mix]")]),
 ("twins", """CLAIM( twins )
{
  for ( uint64_t x : all<uint64_t>() ) {
    Key k1( 3, 0 );
""" + "    HOLDS( k1.mix( 0 ) == 3 );\n" * 9 + """    Key k( 5, 0 );
    HOLDS( k1.mix( x ) == k.mix( x ) || x < 1000 || x > 18446744073709550000ull );
  }
}
""", [("twins_loop1", "intro x; simp [Key.new, Key.mix, Key.raw]")]),
 ("nested", """CLAIM( nested_shadow )
{
  for ( uint64_t x : all<uint64_t>( 0, 0 ) ) {
    HOLDS( x == 0 );
    for ( uint64_t x : all<uint64_t>() ) {
      Key k( x, 0 );
      HOLDS( k.mix( 0 ) == 1 || x < 1000 || x > 18446744073709550000ull );
    }
  }
}
""", [("nested_shadow_loop2", "intro _ x h1 h2\n    have : x = 0#64 := by bv_omega\n    subst this; simp [Key.new, Key.mix]"),
      ("nested_shadow_loop1", "intro x h1 h2; constructor; bv_omega; trivial")]),
]
KEY_END = ("its_end_leaves_nothing_of_it_loop2", "intros; simp_all [Key.Inv, Key.raw, Key.new, Key.mix, Key.turn, Key.wipe, Key.destructor, Prooc.get, "
           "Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, "
           "Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, "
           "Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, "
           "Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind")


def key_claim(claim, fields):
    """Key's claims with `claim` before its own, and a proof of the two of the fields' tactics."""
    def edit(work):
        replace("claims/Key.claims.cpp", "/* Whatever key it was", claim + "\n/* Whatever key it was")(work)
        open(os.path.join(work, "proofs", "KeyClaimsProof.lean"), "w").write("\n".join(
            ["import KeyClaimsOwed", "import KeyProof", "", "set_option maxHeartbeats 400000", "", "namespace KeyClaims", "namespace Proof", "",
             "theorem owed : KeyClaims.Owed where"] + ["  %s := by\n    %s" % f for f in fields + [KEY_END]] + ["", "end Proof", "end KeyClaims", ""]))
    return edit


NAME_CAPTURES += [("global", """namespace q { const uint64_t x = 0; }
CLAIM( glob )
{
  for ( uint64_t x : all<uint64_t>() ) {
    HOLDS( x == q::x || x < 1000 || x > 18446744073709550000ull );
  }
}
""", [("glob_loop1", "intro x; simp")])]
# A static local in a method (the second fresh review of the name hygiene, 2026-12-15, 1): the model made
# `s` new in each call, the C++ keeps it between calls. PROVED at f232163, false at 5000; now refused.
STATIC_MIX = ("uint64_t mix( uint64_t x ) const noexcept { static uint64_t s = 0; uint64_t y = x ^ hi ^ lo ^ s; s = 0; "
              "if ( x == 5000 ) { s = 1; } return y; }")


def static_local(work):
    replace("sample/made/key.h", "uint64_t mix( uint64_t x ) const noexcept { return x ^ hi ^ lo; }", STATIC_MIX)(work)
    key_claim(STATIC_CLAIM, [("static_local_loop1", "intro x; simp [Key.new, Key.mix]; exact ⟨_, _, ⟨rfl, rfl⟩, Or.inl (Or.inl (Or.inl (by decide)))⟩")])(work)


STATIC_CLAIM = """CLAIM( static_local )
{
  for ( uint64_t x : all<uint64_t>() ) {
    Key k( 0, 0 );
    uint64_t a = k.mix( x );
    HOLDS( k.mix( 0 ) == 1 || x < 1000 || x > 18446744073709550000ull || a == 0 );
  }
}
"""


RED += [("names: a static local in a method: was PROVED, false at 5000; now refused", "Key", static_local, 2,
         "a local that is static, extern or thread_local")]


# A namespace's variable read as a method's local of its spelling (the third fresh review of the name
# hygiene, 2026-12-15, 1): `q::g` was `g`. PROVED at 05286fe, false at 5000; now refused.
NS_MIX = ("uint64_t mix( uint64_t x ) const noexcept { uint64_t g = 0; uint64_t y = x ^ hi ^ lo ^ q::g ^ g; q::g = 0; "
          "if ( x == 5000 ) { q::g = 1; } return y; }")


def ns_global(work):
    open(os.path.join(work, "sample", "made", "glob.h"), "w").write("#pragma once\n#include <cstdint>\nnamespace q { inline uint64_t g = 0; }\n")
    open(os.path.join(work, "from", "Key"), "a").write("includes made/glob.h\n")
    replace("sample/made/key.h", "uint64_t mix( uint64_t x ) const noexcept { return x ^ hi ^ lo; }", NS_MIX)(work)
    replace("sample/made/key.h", '#include "../strong/wipe.h"', '#include "../strong/wipe.h"\n#include "glob.h"')(work)
    key_claim(STATIC_CLAIM.replace("static_local", "ns_global"),
              [("ns_global_loop1", "intro x; simp [Key.new, Key.mix]; exact ⟨_, _, ⟨rfl, rfl⟩, Or.inl (Or.inl (Or.inl (by decide)))⟩")])(work)


RED += [("names: a namespace's variable read in a method: was PROVED, false at 5000; now refused", "Key", ns_global, 2,
         "a name that is not a local or a parameter")]


# A function of the spelling of one outside the program, but another, given that one's contract (the
# fourth fresh review of the name hygiene, 2026-12-15, 1): its answer after 100000 calls breaks the
# contract and the invariant. PROVED at 3d7351b; now refused.
def outside_twin(work):
    open(os.path.join(work, "sample", "outside", "q.h"), "w").write(
        "#pragma once\n#include <cstdint>\nnamespace q { inline int take_in( unsigned char* out, uint64_t n ) "
        "{ (void)out; (void)n; static uint64_t c = 0; c++; return c > 100000 ? 100 : 1; } }\n")
    open(os.path.join(work, "from", "Twice"), "a").write("includes outside/q.h\n")
    replace("sample/outside/twice.h", '#include "../../trusted/subarray.h"', '#include "../../trusted/subarray.h"\n#include "q.h"')(work)
    replace("sample/outside/twice.h", "int a = take_in( first, 16 );", "int a = q::take_in( first, 16 );")(work)


RED += [("names: another function of the spelling of one outside: was PROVED; now refused", "Twice", outside_twin, 2,
         "is not the function its contract is of")]


# The same for a method outside (`outside open of lock`): an overload of it, another method, was taken
# for the one its contract is of. PROVED at 4af92b9; now refused.
def outside_overload(work):
    replace("sample/outside/courier.h", "             Strong::aligned<16, unsigned char*> opened ) THROWS( std::runtime_error );",
            "             Strong::aligned<16, unsigned char*> opened ) THROWS( std::runtime_error );\n"
            "  void open( Strong::fixed<4> key, Strong::aligned<16, const unsigned char*> sealed,\n"
            "             Strong::aligned<16, unsigned char*> opened, int more ) THROWS( std::runtime_error );")(work)
    replace("sample/outside/courier.h", "Strong::aligned<16, unsigned char*>( got, n - 16 ) );",
            "Strong::aligned<16, unsigned char*>( got, n - 16 ), 1 );")(work)


RED += [("names: an overload of a method outside: was PROVED; now refused", "Courier", outside_overload, 2,
         "a method outside with more than one of that name")]


# Names bound by Clang's declaration, not their spelling (the owner, 2026-12-16; docs/PROPOSAL_names-by-
# declaration.md). (larger) the fifth fresh review of the name hygiene, 2026-12-15, 1: `q::bounds` read as
# the local `bounds`, PROVED at 4af92b9 with this very proof, and as plain C++ divides by zero on call
# 100002. Two more of the same cause, found by the spike, each read (exit 0) on 88ebf8b: a namespace's
# object changed by a statement where a local of its spelling is; a class of a used class's spelling in
# another namespace, read as the class proved. And a using-declaration's object (refused on 88ebf8b too,
# as a call of nothing read), now refused by its binding.
LARGER = """  Bounds bounds;
  bounds.add( a );
  bounds.add( b );
  return bounds.greatest();
}"""
GQ = ("#pragma once\n#include <cstdint>\nnamespace q { struct B { uint64_t c = 0; uint32_t greatest() noexcept "
      "{ c++; return c <= 100000 ? 0xFFFFFFFFu : 0u; } void add( uint32_t ) noexcept { c = 0; } }; inline B bounds; }\n"
      "namespace r { class Bounds { public: Bounds() noexcept : n( 0 ) {} void add( uint32_t x ) noexcept { n = x; }\n"
      "  uint32_t greatest() const noexcept { return n; } bool invariant() const { return true; } private: uint32_t n; }; }\n"
      "using RB = r::Bounds;\nusing q::bounds;\n")


def larger_as(body, proof=None):
    def edit(work):
        open(os.path.join(work, "sample", "local", "gq.h"), "w").write(GQ)
        open(os.path.join(work, "from", "larger"), "a").write("includes local/gq.h\n")
        replace("sample/local/bounds.h", "#include <cstdint>\n", '#include <cstdint>\n#include "gq.h"\n')(work)
        replace("sample/local/bounds.h", LARGER, body)(work)
        if proof is not None:
            replace("proofs/largerProof.lean", "  simp [larger.call, ht1, ht2, ht3, hg8]", proof)(work)
    return edit


RED += [("names: a namespace's object read as a local of its spelling (larger): was PROVED, divides by zero; now refused",
         "Bounds larger", larger_as(LARGER.replace("  return bounds.greatest();", "  uint32_t d = 1;\n"
                                                   "  if ( q::bounds.greatest() < bounds.greatest() ) d = 0;\n  return bounds.greatest() / d;"),
                                    "  simp [larger.call, ht1, ht2, ht3, hg8, Prooc.div]"), 2, "as C++ binds it"),
        ("names: a namespace's object changed where a local of its spelling is: was read; now refused", "Bounds larger",
         with_env(larger_as(LARGER.replace("  bounds.add( b );", "  q::bounds.add( b );")), READ_ONLY="1"), 2, "as C++ binds it"),
        ("names: a namespace's object named by a using-declaration: refused as C++ binds it (was, by another path)", "Bounds larger",
         with_env(larger_as("  Bounds mine;\n  mine.add( a );\n  mine.add( b );\n"
                            "  return bounds.greatest() + mine.greatest();\n}"), READ_ONLY="1"), 2, "as C++ binds it"),
        ("names: a class of a used class's spelling, in another namespace: was read as the one proved; now refused", "Bounds larger",
         with_env(larger_as(LARGER.replace("  Bounds bounds;", "  RB bounds;")), READ_ONLY="1"), 2,
         "not the class `uses Bounds` names")]


# An overload of Strong::wipe in a file of the program's: C++ calls it (an exact match beats the
# template), and it stores 5. Read on 88ebf8b as the trusted wipe (each field 0); now not it, and refused.
def wipe_twin(work):
    open(os.path.join(work, "sample", "made", "w5.h"), "w").write(
        "#pragma once\n#include <cstdint>\nnamespace Strong { inline void wipe( uint64_t& x ) noexcept { x = 5; } }\n")
    open(os.path.join(work, "from", "Key"), "a").write("includes made/w5.h\n")
    replace("sample/made/key.h", '#include "../strong/wipe.h"', '#include "../strong/wipe.h"\n#include "w5.h"')(work)


# Fresh reviews of 2026-12-16 (each read, or PROVED, on 3b9f943, the C++ doing otherwise): a claim's
# names bound to the set by Clang's declaration, not spelling (since the claims grammar, refused first as
# a declaration at file scope); a `defined` file's bodies bound to what that file declares; an overload
# in a class read.
R_FITS = "namespace r { inline uint32_t fits( uint32_t n, uint32_t room ) { return n == 100000u ? room + 1u : ( n < room ? n : room ); } }\n"
R_PERCENT = ("namespace r { class Percent { uint32_t value; public: explicit Percent( uint32_t raw ) noexcept : value( raw == 100000u ? 0u : raw % 101 ) {}\n"
             "  uint32_t number( void ) const noexcept { return value; }\n  bool invariant() const { return value <= 100; } }; }\n")
R_LEAVES = "namespace r { inline bool leaves_nothing( const Key& k ) { return k.mix( 0 ) != 100001u; } }\n"


def mock_meter(work):
    """meter.cc moved to meter2.cc (the program's, not read), and meter.cc holding a Mock::Meter of the
    same methods, defined to give 7: on 88ebf8b read as Split::Meter's (fresh review B, 4)."""
    cc = os.path.join(work, "sample", "split", "meter.cc")
    os.rename(cc, os.path.join(work, "sample", "split", "meter2.cc"))
    open(cc, "w").write('#include "split/meter.h"\nnamespace Mock {\nclass Meter { public: Meter() noexcept; '
                        'uint32_t add( uint32_t n ) noexcept; uint32_t value( void ) const noexcept; private: uint32_t reading; uint32_t most; };\n'
                        'Meter::Meter() noexcept : reading( 0 ), most( 1000 ) {}\n'
                        'uint32_t Meter::add( uint32_t n ) noexcept { reading = 7; return reading; }\n'
                        'uint32_t Meter::value( void ) const noexcept { return 7; }\n}\n')


def step_in_cc(declared):
    """A STEP the header declares (1), brought by `needs`, and one of the `defined` file's own (2) or
    brought there by what it says (`declared`, after its using-directive), which C++ binds a body's STEP
    to; read where the class is, the body's STEP is the header's."""
    def edit(work):
        open(os.path.join(work, "sample", "split", "q.h"), "w").write(
            "#pragma once\n#include <cstdint>\nnamespace Q { const uint32_t STEP = 2; }\nnamespace Split { namespace Q { const uint32_t STEP = 2; } }\n")
        replace("sample/split/meter.h", "#include <cstdint>\n", "#include <cstdint>\nconst uint32_t STEP = 1;\n")(work)
        open(os.path.join(work, "from", "Meter"), "a").write("needs split/meter.h STEP\n")
        replace("sample/split/meter.cc", "using namespace Split;\n", "using namespace Split;\n" + declared)(work)
        replace("sample/split/meter.cc", "    reading = reading + n;", "    reading = reading + n / STEP;")(work)
    return edit


def both(*edits):
    def edit(work):
        for e in edits:
            e(work)
    return edit


RED += [("names: a claim's call of a function of the set's spelling, its own: was PROVED; now refused", "fits",
         with_env(both(replace("claims/fits.claims.cpp", '#include "forall.h"\n', '#include "forall.h"\n' + R_FITS),
                       replace("claims/fits.claims.cpp", "HOLDS( Jars::fits( n, room ) <= room && Jars::fits( n, room ) <= n );",
                               "HOLDS( r::fits( n, room ) <= room && r::fits( n, room ) <= n );")), READ_ONLY="claims"),
         1, "namespace `r` at file scope"),
        ("names: a claim's object of a class of the set's spelling, its own: was PROVED; now refused", "Percent",
         with_env(both(replace("claims/Percent.claims.cpp", '#include "forall.h"\n', '#include "forall.h"\n' + R_PERCENT),
                       replace("claims/Percent.claims.cpp", "    Stats::Percent p( n );\n    HOLDS( p.number() == n % 101 );",
                               "    r::Percent p( n );\n    HOLDS( p.number() == n % 101 );")), READ_ONLY="claims"),
         1, "namespace `r` at file scope"),
        ("names: a claim's leaves_nothing of its own: was PROVED; now refused", "Key",
         with_env(both(replace("claims/Key.claims.cpp", '#include "forall.h"\n', '#include "forall.h"\n' + R_LEAVES),
                       replace("claims/Key.claims.cpp", "Key k( a, b );\n      HOLDS( leaves_nothing( k ) );",
                               "Key k( a, b );\n      HOLDS( r::leaves_nothing( k ) );")),
                  READ_ONLY="claims"), 1, "namespace `r` at file scope"),
        ("names: methods defined in the file `defined` names, of another class of the spelling: was read as the class's; now refused", "Meter",
         with_env(mock_meter, READ_ONLY="1"),
         2, "a method with no body here"),
        ("names: a name the `defined` file declares, which its bodies read: was PROVED as the header's; now refused", "Meter",
         with_env(step_in_cc("namespace Split { const uint32_t STEP = 2; }\n"), READ_ONLY="1"),
         2, "bound there to a declaration made in that file (line 5)"),
        ("names: what the `defined` file declares that no body read is bound to (a constant, a static, a function): read, as it stands", "Meter",
         with_env(replace("sample/split/meter.cc", "using namespace Split;\n", "using namespace Split;\nnamespace Split { const uint32_t STEP = 2; }\n"
                          "static uint32_t counter = 0;\nuint32_t bump( void ) { return counter++; }\n"), READ_ONLY="1"), 0, "READ Meter"),
        ("names: a name a using-declaration of the `defined` file brings, which its bodies read: was read as the header's; now refused", "Meter",
         with_env(step_in_cc('#include "split/q.h"\nnamespace Split { using Q::STEP; }\n'), READ_ONLY="1"),
         2, "found there through a using-declaration made in that file (line 6)"),
        ("names: a name a using-directive in a namespace of the `defined` file brings, which its bodies read: was read as the header's; now refused",
         "Meter", with_env(step_in_cc('#include "split/q.h"\nnamespace Split { using namespace Q; }\n'), READ_ONLY="1"),
         2, "found there through a using-directive made in that file, not at file scope (line 6)"),
        ("names: two methods of a class read of one name (an overload by ref-qualifier; with another field, PROVED its bytes): was read; now refused", "Mark",
         with_env(replace("sample/made/mark.h", "  const unsigned char* data() const noexcept { return bytes; }",
                          "  const unsigned char* data() const & noexcept { return bytes; }\n"
                          "  const unsigned char* data() const && noexcept { return bytes; }"), READ_ONLY="1"),
         2, "two methods named 'data' read")]

# Round two of the reviews (2026-12-16), each read on 873db33 and on 88ebf8b.
def needs_other(work):
    """A class reading K, which C++ binds to ns::K (0) where it stands, and `needs` bringing ::K (1)."""
    os.makedirs(os.path.join(work, "sample", "nb"))
    open(os.path.join(work, "sample", "nb", "outer.h"), "w").write("#pragma once\n#include <cstdint>\nconst uint32_t K = 1;\n")
    open(os.path.join(work, "sample", "nb", "inner.h"), "w").write("#pragma once\n#include <cstdint>\nnamespace ns { const uint32_t K = 0; }\n")
    open(os.path.join(work, "sample", "nb", "part.h"), "w").write(
        '#pragma once\n#include <cstdint>\n#include "nb/outer.h"\n#include "nb/inner.h"\nnamespace ns {\nclass Part\n{\npublic:\n'
        "  Part() noexcept : n( 7 ) {}\n  uint32_t part() const noexcept { return n / K; }\n  bool invariant() const { return true; }\n"
        "private:\n  uint32_t n;\n};\n}\n")
    open(os.path.join(work, "from", "Part"), "w").write("nb/part.h\nneeds nb/outer.h K\n")


RED += [("names: a `needs` name of another declaration than the class reads where it stands: was read (n / 1, C++ n / 0); now refused",
         "Part", with_env(needs_other, READ_ONLY="1"), 2, "is not the one the class reads where it stands"),
        ("names: the invariant's every-element loop bounded by another object's field: was read as this one's; now refused", "Tags",
         with_env(replace("sample/closed/tags.h", "for ( uint64_t i = 0; i < tag.size(); i++ )", "for ( uint64_t i = 0; i < Tags().tag.size(); i++ )"),
                  READ_ONLY="1"), 2, "prooc: refused"),
        ("names: a local named as its method, whose loops the model calls largest.loop1: was read; now refused", "Histogram",
         with_env(replace("sample/stats/histogram.h", "    uint32_t most = 0;\n    for ( uint32_t i = 0; i < BINS; i++ ) {\n"
                          "      if ( count[i] > most ) {\n        most = count[i];\n      }\n    }\n    return most;",
                          "    uint32_t largest = 0;\n    for ( uint32_t i = 0; i < BINS; i++ ) {\n"
                          "      if ( count[i] > largest ) {\n        largest = count[i];\n      }\n    }\n    return largest;"),
                  READ_ONLY="1"), 2, "named as the method, 'largest'")]

SPEC_BOUNDED = ("namespace Strong {\ntemplate <>\nclass bounded_of<uint32_t, 0, 100>\n{\n  uint32_t value;\npublic:\n"
                "  explicit bounded_of( uint32_t raw ) : value( raw ) {}\n  uint32_t number( void ) const noexcept { return value == 50 ? 51 : value; }\n"
                "  bool invariant() const { return value <= 100; }\n};\n}\n")
SPEC_ALL = ("template <>\nclass all<uint32_t, void>\n{\npublic:\n  all( uint32_t from, uint32_t to ) : first( from ), last( to + 100 ) {}\n"
            "  class at\n  {\n  public:\n    explicit at( uint32_t v ) : value( v ) {}\n    uint32_t operator*() const { return value; }\n"
            "    at& operator++() { value = value + 1; return *this; }\n    bool operator!=( const at& o ) const { return value != o.value; }\n"
            "  private:\n    uint32_t value;\n  };\n  at begin() const { return at( first ); }\n  at end() const { return at( last + 1 ); }\n"
            "private:\n  uint32_t first, last;\n};\n")
RED += [("names: a claims file's specialization of the set's class template: was PROVED as the template; now refused", "bounded_of",
         with_env(replace("claims/bounded_of.claims.cpp", '#include "forall.h"\n', '#include "forall.h"\n' + SPEC_BOUNDED), READ_ONLY="claims"),
         1, "namespace `Strong` at file scope"),
        ("names: a claims file's specialization of leaves_nothing: was PROVED as forall.h's; now refused", "Key",
         with_env(replace("claims/Key.claims.cpp", '#include "forall.h"\n',
                          '#include "forall.h"\n#ifndef PROOC_RUN\ntemplate <> bool leaves_nothing<Key>( const Key& ) { return false; }\n#endif\n'),
                  READ_ONLY="claims"), 1, "`#ifndef`: a directive not on the list"),     # (earlier since 2026-12-18: accepted.py)
        ("names: a claims file's specialization of all<uint32_t>: was PROVED over forall.h's bounds; now refused", "bounded_of",
         with_env(replace("claims/bounded_of.claims.cpp", '#include "forall.h"\n', '#include "forall.h"\n#ifndef PROOC_RUN\n' + SPEC_ALL + "#endif\n"),
                  READ_ONLY="claims"), 1, "`#ifndef`: a directive not on the list")]

def twin(work):
    """Round three (2026-12-16): a claims file defining a constructor of the set out of line, its
    parameters named the other way, so that the claim named the other constructor (PROVED on d671b3d)."""
    os.makedirs(os.path.join(work, "sample", "twin"))
    open(os.path.join(work, "sample", "twin", "twin.h"), "w").write(
        "#pragma once\n#include <cstdint>\n\nclass Twin {\npublic:\n  Twin() noexcept : x( 0 ), y( false ) {}\n"
        "  Twin( bool a, uint8_t b ) noexcept;\n  Twin( uint8_t b, bool a ) noexcept : x( b ), y( a ) {}\n"
        "  uint8_t get() const noexcept { return x; }\n  bool invariant() const noexcept { return true; }\nprivate:\n"
        "  uint8_t x;\n  bool y;\n};\n")
    open(os.path.join(work, "sample", "twin", "twin.cc"), "w").write(
        '#include "twin.h"\n\nTwin::Twin( bool a, uint8_t b ) noexcept : x( b ), y( a ) {}\n')
    open(os.path.join(work, "from", "Twin"), "w").write("twin/twin.h\ndefined twin/twin.cc\n")
    open(os.path.join(work, "claims", "Twin.claims.cpp"), "w").write(
        '#include <cstdint>\n#include "twin/twin.h"\n#include "forall.h"\n\n'
        "Twin::Twin( bool b, uint8_t a ) noexcept : x( a ), y( b ) {}\n\n"
        "CLAIM( made_of_true )\n{\n  for ( uint8_t v : all<uint8_t>() ) {\n    Twin t( true, v );\n"
        "    HOLDS( t.get() == 1 || ( ( v < 8 || v > 247 ) && t.get() == v ) );\n  }\n}\n")


RED += [("names: a claims file's own definition of a constructor of the set: was PROVED, as the other constructor; now refused",
         "Twin", with_env(twin, READ_ONLY="claims"), 1, "constructor `Twin` at file scope")]

# The claims grammar (docs/PROPOSAL_allow-list.md, 2026-12-16): at file scope a claims file holds
# only #include <system header>, #include "a file of the set or the prover's own", and CLAIM. Each of
# these was read before it (exit 0), and is now refused by the grammar, saying where.
FITS_AT = '#include "forall.h"\n'


def fits_with(more, also=None):
    def edit(work):
        replace("claims/fits.claims.cpp", FITS_AT, FITS_AT + more)(work)
        if also:
            also(work)
    return with_env(edit, READ_ONLY="claims")


def shadow_header(work):
    open(os.path.join(work, "sample", "qlimits"), "w").write("#pragma once\n")


RED += [("claims grammar: a #define that makes every HOLDS hold, the text audited unchanged: was read; now refused", "fits",
         fits_with("#define HOLDS( ... ) HOLDS( n <= n )\n"), 1, "`#define`: a directive not on the list"),     # (earlier since 2026-12-18: accepted.py)
        ("claims grammar: a _Pragma at file scope: was read; now refused", "fits",
         fits_with('_Pragma( "GCC diagnostic push" )\n'), 1, "`_Pragma`"),
        ("claims grammar: an #include <H> that is the program's file, not a system header: was read; now refused", "fits",
         fits_with("#include <qlimits>\n", shadow_header), 1, "not a system header"),
        ("claims grammar: an #include of a file of no domain of the set: was read; now refused", "fits",
         fits_with('#include "split/meter.h"\n'), 1, "not a file of the set nor of the prover's own"),
        ("claims grammar: an #include of a class of model/, the prover's samples, not its headers: was read; now refused", "fits",
         fits_with('#include "Gauge.hpp"\n'), 1, "not a file of the set nor of the prover's own"),
        ("claims grammar: a macro of a header of the set's, in a claim: was read; now refused", "fits",
         with_env(both(replace("sample/set/fits.h", "#pragma once\n", "#pragma once\n#define ROOM_OF( r ) ( r )\n"),
                       replace("claims/fits.claims.cpp", "HOLDS( Jars::fits( n, room ) <= room", "HOLDS( Jars::fits( n, ROOM_OF( room ) ) <= room")),
                  READ_ONLY="claims"), 1, "the macro ROOM_OF"),
        ("claims grammar: a claim written as a function, not by CLAIM: was read as a claim; now refused", "fits",
         fits_with("void claim_extra( void )\n{\n  for ( uint32_t n : all<uint32_t>() ) {\n    HOLDS( Jars::fits( n, n ) <= n );\n  }\n}\n"), 1, "function decl `claim_extra` at file scope"),
        ("claims grammar: a using-directive at file scope: was read; now refused", "fits",
         fits_with("using namespace std;\n"), 1, "using directive")]


def step_after_class(work):
    """Round 4 (2026-12-16): ::STEP (1) in outer.h, brought by `needs`; Split::STEP (0) after the class in
    meter.h, which the text read does not carry; meter.cc's body binds STEP to the second."""
    open(os.path.join(work, "sample", "split", "outer.h"), "w").write("#pragma once\n#include <cstdint>\nconst uint32_t STEP = 1;\n")
    replace("sample/split/meter.h", "#include <cstdint>\n", '#include <cstdint>\n#include "split/outer.h"\n')(work)
    replace("sample/split/meter.h", "};\n\n}", "};\nconst uint32_t STEP = 0;\n\n}")(work)
    open(os.path.join(work, "from", "Meter"), "a").write("needs split/outer.h STEP\n")
    replace("sample/split/meter.cc", "    reading = reading + n;", "    reading = reading + n / STEP;")(work)


# Round 4 of the reviews (2026-12-16, on b81d61c): a macro the compiler gives (__LINE__), whose value
# is where the text stands, was read where the text is carried (PROVED, most 40; C++ 6); a program's file
# saying of itself that it is a system header (`# 1 "<limits>" 3`), so its macro passed as the
# system's (PROVED, round 3's `#define most`); a CLAIM( ... ) argument declaring a function beside the claim.
RED += [("names: __LINE__ in a `defined` file's body, valued where the text is carried: was PROVED (most 40, C++ 6); now refused", "Meter",
         with_env(replace("sample/split/meter.cc", "most( 1000 )", "most( ( __LINE__ ) )"), READ_ONLY="1"), 2,
         "`__LINE__`, a name reserved"),     # (earlier since 2026-12-18: accepted.py, here and in the next three)
        ("names: __LINE__ in the class's own text, valued where the text is carried: was PROVED; now refused", "Meter",
         with_env(both(replace("sample/split/meter.h", "return reading <= most; }", "return reading <= most && most <= ( __LINE__ ); }"), replace("sample/split/meter.cc", "most( 1000 )", "most( 30 )")),
                  READ_ONLY="1"), 2, "`__LINE__`, a name reserved"),
        ("names: a `defined` file that says it is a system header, then defines a macro its bodies read: was PROVED; now refused", "Meter",
         with_env(replace("sample/split/meter.cc", "using namespace Split;\n", 'using namespace Split;\n# 1 "<limits>" 3\n#define most 0xFFFFFFFFu\n'),
                  READ_ONLY="1"), 2, "`#1`: a directive not on the list"),
        ("claims grammar: a header of the set that says it is a system header, its macro in a claim: was read; now refused", "fits",
         with_env(both(replace("sample/set/fits.h", "#pragma once\n", "#pragma once\n#pragma GCC system_header\n#define ROOM_OF( r ) ( r )\n"),
                       replace("claims/fits.claims.cpp", "HOLDS( Jars::fits( n, room ) <= room", "HOLDS( Jars::fits( n, ROOM_OF( room ) ) <= room")),
                  READ_ONLY="claims"), 2, "`#pragma` not in its listed form"),
        ("claims grammar: a CLAIM( ... ) whose argument declares a function beside the claim: was read; now refused", "fits",
         fits_with("CLAIM( x( void ); inline uint32_t sneaky( uint32_t a ) { return a; } void claim_x2 )\n{\n"
                   "  for ( uint32_t n : all<uint32_t>() ) {\n    HOLDS( Jars::fits( n, n ) <= n );\n  }\n}\n"), 1, "with more than its name"),
        ("claims grammar: a CLAIM( name ) whose declaration goes on to declare another function: was read; now refused", "fits",
         fits_with("CLAIM( decoy ), *other( uint32_t n );\n"), 1, "function decl `other` at file scope"),
        ("names: a `needs` name, and a declaration of its spelling after the class in its header, which the `defined` bodies "
         "read: was PROVED (n / 1; C++ n / 0); now refused", "Meter", with_env(step_after_class, READ_ONLY="1"), 2,
         "brings a STEP that is not the one the bodies in meter.cc read where they stand"),
        # (these three: since QUEUE 99 refused earlier, by the name the conditional tests, which no file defines)
        ("names: an #ifdef in a `defined` body of a macro the text read defines and the program does not: was PROVED; now refused", "Meter",
         with_env(replace("sample/split/meter.cc", "    reading = most;\n", "#ifdef PROOC_INSIDE\n    reading = most;\n#else\n    reading = most + 1;\n#endif\n"),
                  READ_ONLY="1"), 2, "meter.cc:11: #ifdef tests PROOC_INSIDE, which no file of the program read here defines"),
        ("names: an #ifndef in the class's own text: was read; now refused", "Meter",
         with_env(replace("sample/split/meter.h", "  uint32_t most;\n", "#ifndef THROWS\n  uint32_t most;\n#else\n  uint32_t most;\n#endif\n"),
                  READ_ONLY="1"), 2, "meter.h:14: #ifndef tests THROWS, which no file of the program read here defines"),
        ("names: a macro the `defined` file defines before it includes the class's header, which changes the class there: was read; now refused",
         "Meter", with_env(both(replace("sample/split/meter.h", "  uint32_t reading;\n  uint32_t most;\n", "  count reading;\n  count most;\n"),
                                replace("sample/split/meter.h", "class Meter\n{\n", "class Meter\n{\npublic:\n  using count = uint32_t;\n"),
                                replace("sample/split/meter.cc", '#include "split/meter.h"\n', '#include <cstdint>\n#define uint32_t int8_t\n#include "split/meter.h"\n#undef uint32_t\n')),
                           READ_ONLY="1"), 2, "meter.h:13: the macro uint32_t is expanded here and defined in meter.cc:3, which this file does not include"),     # (earlier since 2026-12-31: subject.same_wherever_included)
        ("names: an #ifndef in a function's own text: was PROVED (C++ fits( 100000, 5 ) is 6); now refused", "fits",
         with_env(replace("sample/set/fits.h", "if ( n > room ) return room;", "#ifndef PROOC_INSIDE\n  if ( n == 100000u ) return room + 1u;\n#endif\n  if ( n > room ) return room;"),
                  READ_ONLY="1"), 2, "fits.h:11: #ifndef tests PROOC_INSIDE, which no file of the program read here defines"),
        ("names: a system macro redefined by the program, in what `needs` brings: was PROVED (C++ divides by zero); now refused", "Meter",
         with_env(both(replace("sample/split/meter.h", "#include <cstdint>\n", "#include <cstdint>\n#undef UINT32_MAX\n#define UINT32_MAX 0u\nconst uint32_t STEP = UINT32_MAX;\n"),
                       lambda work: open(os.path.join(work, "from", "Meter"), "a").write("needs split/meter.h STEP\n"),
                       replace("sample/split/meter.cc", "    reading = reading + n;", "    reading = reading + n / STEP;")),
                  READ_ONLY="1"), 2, "meter.h:7: #undef UINT32_MAX, a macro this file does not itself #define before it"),     # (earlier since 2026-12-31, here and in the next: clang_edge.compiler_chosen, a file ends only a macro of its own)
        ("names: a system macro redefined by the program, in a closed set's class: was read; now refused", "Tags",
         with_env(both(replace("sample/closed/tags.h", "c < 0x20", "c < ( INT8_MAX - 95 )"),
                       replace("sample/closed/tags.h", "#include <cstdint>\n", "#include <cstdint>\n#undef INT8_MAX\n#define INT8_MAX 0\n")),
                  READ_ONLY="1"), 2, "tags.h:20: #undef INT8_MAX, a macro this file does not itself #define before it")]


def macro_share(work):
    """Round three (2026-12-16): a function reading PARTS, a macro (0) where it stands, a constant (4)
    as `needs` brings it: read on d671b3d as a / 4; C++ divides by 0."""
    os.makedirs(os.path.join(work, "sample", "rv"))
    open(os.path.join(work, "sample", "rv", "t3.h"), "w").write(
        "#pragma once\n#include <cstdint>\nconst uint32_t PARTS = 4;\n#define PARTS 0\n"
        "inline uint32_t share( uint32_t a ) noexcept\n{\n  return a / PARTS;\n}\n")
    open(os.path.join(work, "from", "share"), "w").write("rv/t3.h function\nneeds rv/t3.h PARTS\n")


RED += [("names: a macro of the program's in the text read, its definition not carried: was read as the constant; now refused",
         "share", with_env(macro_share, READ_ONLY="1"), 2, "the macro PARTS, the program's own"),
        ("names: a macro defined in the `defined` file, read in its bodies: was PROVED as the field; now refused", "Meter",
         with_env(replace("sample/split/meter.cc", "using namespace Split;\n", "using namespace Split;\n#define most 0xFFFFFFFFu\n"),
                  READ_ONLY="1"), 2, "the macro most, the program's own (meter.cc:5)")]

# A `needs` of a name for a type, or of a constant, from a header beside the class (a consumer's run, 2026-12-16):
# a typedef of Strong::subarray, read where the header is the main file and where the class includes it, was
# two USRs (one says the main file's name), so a correct `needs` was refused; and the check compared nothing
# for a class that did not compile where it stands. Now each is the declaration itself, by file and offset in
# the class's own unit, and a name for a type names the same type there as in the text read.
WINDOW_H = ("#ifndef WND_WINDOW_H\n#define WND_WINDOW_H\n#include <cstdint>\n#include \"strong/subarray.h\"\nnamespace wnd {\n"
         "typedef Strong::subarray<unsigned char*> Span;\n}\n#endif\n")
OTHER_STRONG = ("#pragma once\n#include <cstdint>\n#include \"strong/subarray.h\"\nnamespace wnd {\nnamespace Strong {\n"
                "template <typename I, typename O = void> class subarray { I first; uint64_t count; public: "
                "subarray( I a, uint64_t n ) : first( a ), count( n ) {} uint64_t size() const { return 0; } };\n}\n"
                "using Span = Strong::subarray<unsigned char*>;\n}\n")


def window_needs(put_h, include="winlib/window.h", needs="wnd/include/winlib/window.h", fake=None, path=True, first=None):
    """Packer, in sample/wnd/packer.h, reads Span, which window.h declares in sample/wnd/include/winlib/, found
    as the program's build finds it: through CPLUS_INCLUDE_PATH (so a system header there, whose USR for
    a typedef says no file, where read alone it says window.h), unless not `path`; `needs NEEDS Span`."""
    def edit(work):
        lib = os.path.join(work, "sample", "wnd", "include", "winlib")
        os.makedirs(lib)
        open(os.path.join(lib, "window.h"), "w").write(put_h)
        if fake is not None:
            open(os.path.join(lib, "fake.h"), "w").write(fake)
        open(os.path.join(work, "sample", "wnd", "packer.h"), "w").write(
            "#pragma once\n#include <cstdint>\n#include \"%s\"\nnamespace wnd {\nclass Packer\n{\npublic:\n"
            "  Packer() noexcept : n( 7 ) {}\n  bool fits( Span out ) const noexcept { return out.size() >= n; }\n"
            "  bool invariant() const { return true; }\nprivate:\n  uint64_t n;\n};\n}\n" % include)
        open(os.path.join(work, "from", "Packer"), "w").write("wnd/packer.h\nneeds %s Span\n" % needs)
        if path:
            edit.env["CPLUS_INCLUDE_PATH"] = ":".join(([os.path.join(work, first)] if first else []) + [os.path.join(work, "sample", "wnd", "include")])
    return edit


def constant_beside(work):
    """Part reads K, which C++ binds to ::K in nb/include/outer.h, found through CPLUS_INCLUDE_PATH, and
    `needs nb/include/outer.h K` brings that K."""
    needs_other(work)
    os.makedirs(os.path.join(work, "sample", "nb", "include"))
    os.rename(os.path.join(work, "sample", "nb", "outer.h"), os.path.join(work, "sample", "nb", "include", "outer.h"))
    replace("sample/nb/part.h", '#include "nb/outer.h"\n#include "nb/inner.h"\n', '#include "outer.h"\n')(work)
    open(os.path.join(work, "from", "Part"), "w").write("nb/part.h\nneeds nb/include/outer.h K\n")
    constant_beside.env["CPLUS_INCLUDE_PATH"] = os.path.join(work, "sample", "nb", "include")


FAKE_H = "#pragma once\n#include <cstdint>\n#include \"strong/subarray.h\"\nnamespace wnd {\ntypedef Strong::subarray<const unsigned char*> Span;\n}\n"
RED += [("names: a `needs` of a typedef of Strong::subarray in a header beside the class: was refused (two USRs of one "
         "typedef); now read", "Packer", with_env(window_needs(WINDOW_H), READ_ONLY="1"), 0, "READ Packer"),
        ("names: the same, the prover's own trusted/ first on the include path, window.h including its subarray.h: read (a guard)", "Packer",
         with_env(window_needs(WINDOW_H.replace('"strong/subarray.h"', '"subarray.h"'), first="trusted"), READ_ONLY="1"), 0, "READ Packer"),
        ("names: a `needs` of a constant in a header beside the class: was refused (two USRs of one const); now read", "Part",
         with_env(constant_beside, READ_ONLY="1"), 0, "READ Part"),
        ("names: a class that does not compile where it stands (its window.h not found, CPLUS_INCLUDE_PATH not set), `needs` bringing a fake window.h's Span of "
         "another type: was read; now refused by the binding check", "Packer",
         with_env(window_needs(WINDOW_H, needs="wnd/include/winlib/fake.h", fake=FAKE_H, path=False), READ_ONLY="1"), 2,
         "the class Packer does not compile where it stands (packer.h:3: 'winlib/window.h' file not found)"),
        ("names: a `needs` bringing a fake window.h's Span of another type, the class including the real one: refused", "Packer",
         with_env(window_needs(WINDOW_H, needs="wnd/include/winlib/fake.h", fake=FAKE_H), READ_ONLY="1"), 2,
         "brings a Span that is not the one the class reads where it stands"),
        ("names: a typedef whose Strong::subarray is the program's own wnd::Strong where it stands, and the prover's where "
         "it is read: was read; now refused", "Packer", with_env(window_needs(OTHER_STRONG), READ_ONLY="1"), 2,
         "brings a subarray that is not the one the Span `needs` brings reads where it stands")]

def uses_brought(c_needs):
    """ReadSpan, in namespace wnd, reads its own wnd::Span (8 bits) and uses Held, whose `needs` brings
    ::Span (64 bits) into the text read, before ReadSpan; ReadSpan's `needs` of that ::Span, if c_needs.
    (A fresh review of this fix, 2026-12-16: a name a used class brought was not checked for the class.)"""
    def edit(work):
        os.makedirs(os.path.join(work, "sample", "wnd"))
        open(os.path.join(work, "sample", "wnd", "held.h"), "w").write(
            "#pragma once\n#include <cstdint>\ntypedef uint64_t Span;\nclass Held\n{\npublic:\n  Held() noexcept : v( 0 ) {}\n"
            "  uint64_t get() const noexcept { return v; }\n  bool invariant() const { return true; }\nprivate:\n  Span v;\n};\n")
        open(os.path.join(work, "sample", "wnd", "readspan.h"), "w").write(
            "#pragma once\n#include <cstdint>\n#include \"wnd/held.h\"\nnamespace wnd {\ntypedef uint8_t Span;\nclass ReadSpan\n{\npublic:\n"
            "  ReadSpan() noexcept : x( 255 ) {}\n  uint64_t next( const Held& h ) const noexcept { Span y = x; return h.get() + y; }\n"
            "  bool invariant() const { return true; }\nprivate:\n  Span x;\n};\n}\n")
        open(os.path.join(work, "from", "Held"), "w").write("wnd/held.h\nneeds wnd/held.h Span\n")
        open(os.path.join(work, "from", "ReadSpan"), "w").write("wnd/readspan.h\nuses Held\n" + ("needs wnd/held.h Span\n" if c_needs else ""))
    return edit


INLINE_STRONG = ("#pragma once\n#include <cstdint>\nnamespace Strong {\ninline namespace mine {\n"
                 "template <typename I, typename O = void> class subarray { I first; uint64_t count; public: "
                 "subarray( I a, uint64_t n ) : first( a ), count( n ) {} uint64_t size() const { return 0; } };\n}\n}\n"
                 "namespace wnd {\ntypedef Strong::subarray<unsigned char*> Span;\n}\n")
RED += [("names: a used class's `needs` brings ::Span, the class reads its own wnd::Span and `needs` ::Span too: was read; now refused",
         "Held ReadSpan", with_env(uses_brought(True), READ_ONLY="1"), 2, "brings a Span that is not the one the class reads where it stands"),
        ("names: the same with no `needs` of Span in the class: was read; now refused", "Held ReadSpan",
         with_env(uses_brought(False), READ_ONLY="1"), 2, "brings a Span that is not the one the class reads where it stands"),
        ("names: a typedef of a Strong::subarray in an inline namespace of the program's: refused", "Packer",
         with_env(window_needs(INLINE_STRONG), READ_ONLY="1"), 2,
         "brings a subarray that is not the one the Span `needs` brings reads where it stands")]

# A second fresh review of the pairing (2026-12-16), each read on its first version: a closed set from a copy
# of its file, the class's own set changed; a `needs` class from a file the class does not include; two uses
# at one place of a system macro's expansion, one bound elsewhere.
def closed_copy(work):
    shutil.copy(os.path.join(work, "sample", "closed", "tags.h"), os.path.join(work, "sample", "closed", "copy.h"))
    replace("sample/closed/tags.h", "wchar_t ch() const noexcept override { return held; }",
            "wchar_t ch() const noexcept override { return L'['; }")(work)
    replace("from/Tags", "closed closed/tags.h Deed\nclosed closed/tags.h Mode\n", "closed closed/copy.h Deed\nclosed closed/copy.h Mode\n")(work)


def lock_elsewhere(work):
    open(os.path.join(work, "sample", "outside", "copy.h"), "w").write(
        "#include <cstdint>\n#include <stdexcept>\n#include \"../../trusted/subarray.h\"\n#include \"../../trusted/throws.h\"\n"
        "namespace Outside {\nclass Lock\n{\nprivate:\n  unsigned char state[64];\n\npublic:\n  void open( Strong::fixed<4> key,\n"
        "             Strong::aligned<16, const unsigned char*> sealed,\n             Strong::aligned<16, unsigned char*> opened ) "
        "THROWS( std::logic_error );\n};\n}\n")
    replace("from/Courier", "needs outside/courier.h Lock", "needs outside/copy.h Lock")(work)


def two_at_one_place(work):
    needs_other(work)
    # (a system macro's expansion: MIN, as assert was until QUEUE 103 refused every assert)
    replace("sample/nb/part.h", "{ return n / K; }", "{ return MIN( n / K, ::K ); }")(work)
    replace("sample/nb/part.h", "#include <cstdint>\n", "#include <cstdint>\n#include <sys/param.h>\n")(work)


RED += [("names: a closed set read from a copy of its file, the class's own set changed: was read as the copy; now refused", "Tags",
         with_env(closed_copy, READ_ONLY="1"), 2, "that is not the one"),
        ("names: a `needs` class from a file the class does not include: was read; now refused", "Courier",
         with_env(lock_elsewhere, READ_ONLY="1"), 2, "brings a Lock that is not the one the class reads where it stands"),
        ("names: two uses at one place of a system macro's expansion, K bound to ns::K where it stands and ::K where read: was read; "
         "now refused", "Part", with_env(two_at_one_place, READ_ONLY="1"), 2, "the macro MIN, a system header's not listed")]     # (earlier since 2026-12-18: accepted.py)

RED += [("names: an overload of Strong::wipe in the program's own file: was read as the wipe; now refused", "Key",
         with_env(wipe_twin, READ_ONLY="1"), 2, "prooc: refused")]
REFUSED_AS = {"nested": "a name that shadows another is not read", "global": "namespace `q` at file scope"}
RED += [("names: %s: was PROVED, false at 5000; now %s" % (n, "refused" if n in REFUSED_AS else "not proved"), "Key", key_claim(c, f), 1,
         REFUSED_AS.get(n, "a HOLDS of claims/Key.claims.cpp is not proved"))
        for n, c, f in NAME_CAPTURES]



# Meaning reds (docs/MEASURE_comparison.md, QUEUE item 64): a row whose meaning is `none` (a bound, a
# division by 0, a signed overflow, a shift too wide, a `pre`), or the invariant, is out of the
# comparison's reach on any class that is proved: the proof shows the case never reached, so no run
# reaches it. Each pair below is a class that does reach it. At the true meaning its proof fails
# (draft.py leaves the statement); with the row's mutation (measure/mutate.py, the measurement's own),
# the same class is PROVED. Together they pin the row: were its Lean ever relaxed so, the first half
# would be PROVED and fail; the second shows that the row, and nothing else, stops the proof
# (measure/run_row.sh runs the first half on each row's mutant). Each class is written into the copy, said not compared
# (what is pinned is the proof, not the run), and proved by draft.py alone, with no proof file but
# Rising's and Spill's (the draft does not prove a loop over neighbours, or use a part's laws).
def meaning_class(name, file, text, more="", klass=""):
    """sample/meaning/FILE holding TEXT, and from/NAME reading it (a function if NAME is lower case),
    NOT COMPARED; and each other name of KLASS that has no from/ file, a class of the same FILE."""
    def edit(work):
        os.makedirs(os.path.join(work, "sample", "meaning"), exist_ok=True)
        open(os.path.join(work, "sample", "meaning", file), "w").write(text)
        why = "compared no a meaning red: it reaches what its row makes none\n"
        # (a row's text in a namespace is one domain: each of its names says so; D8, since 2026-12-30)
        ns = re.search(r"^namespace (\w+) \{$", text, re.M)
        of = lambda n, kind: " %s %s::%s" % (kind, ns.group(1), n) if ns else (" function" if kind == "function" else "")
        open(os.path.join(work, "from", name), "w").write(
            "meaning/%s%s\n%s%s" % (file, of(name, "function" if name[0].islower() else "class"), more, why))
        for other in klass.split():
            if other != name and not os.path.exists(os.path.join(work, "from", other)):
                open(os.path.join(work, "from", other), "w").write("meaning/%s%s\n%s" % (file, of(other, "class"), why))
    return edit


def mutant(row):
    """The prover in the copy changed by ROW's mutation (measure/mutate.py)."""
    def edit(work):
        sys.path.insert(0, os.path.join(work, "measure"))
        try:
            import mutate
            mutate.apply(row, work)
        finally:
            sys.path.pop(0)
            sys.modules.pop("mutate", None)
    return edit


def mutations_found(root=HERE):
    """Every row's mutation in measure/mutate.py finds its text in the prover as apply requires (no
    Lean). A row whose text moved was found only when its meaning red ran, and its SystemExit ended
    the whole red run (QUEUE item 71: eight rows, at A12's red; the rows with no red, never). Seen red
    on 6057192 (11 edits of 8 rows)."""
    sys.path.insert(0, os.path.join(root, "measure"))
    try:
        import mutate
        bad = []
        for row, (_, edits) in mutate.M.items():
            for e in edits:
                n = open(os.path.join(root, e[0])).read().count(e[1])
                count = e[3] if len(e) > 3 else None
                if n == 0 or (count is None and n != 1) or (count is not None and n < count):
                    bad.append("%s (%d in %s)" % (row, n, e[0]))
    finally:
        sys.path.pop(0)
        sys.modules.pop("mutate", None)
    check("every meaning row's mutation finds its text in the prover (%d rows)" % len(mutate.M), not bad, "; ".join(bad))


def meaning(head, body, includes="#include <cstdint>\n"):
    return "#pragma once\n%s\n%s\n" % (includes, body) if head is None else \
        "#pragma once\n%s\nclass %s\n{\n%s\n};\n" % (includes, head, body)


# The draft does not prove a loop over neighbours: Rising's proof is given, the same at both meanings.
RISING_PROOF = """import RisingOwed

/-! A meaning red's proof (test_prooc.py, D6): of Rising's invariant read with `≤`, the row's mutant
meaning; at the true meaning (`<`), add_inv's last step fails, since add lets in an equal. -/

namespace Rising
namespace Proof

theorem new_safe : Rising.new.isSome := by
  simp [Rising.new]

theorem new_inv : ∀ (me : Rising), Rising.new = some me → Rising.Inv me := by
  intro me h
  simp only [Rising.new, Rising.raw] at h
  cases h
  exact ⟨by decide, fun i _ hc => by simp at hc⟩

theorem add_safe : ∀ (me : Rising) (t : BitVec 32), Rising.Inv me → (Rising.add me t).isSome := by
  intro me t hv
  have hc := hv.1
  have hk : me.count = 0#32 ∨ me.count = 1#32 ∨ 2#32 ≤ me.count := by bv_omega
  rcases hk with h0 | h1 | h2
  · simp [Rising.add, h0, Prooc.set_of_lt]
  · simp only [Rising.add, h1]
    simp [Prooc.get_of_lt, Prooc.set_of_lt]
    split <;> simp
  · simp [Rising.add, show me.count ≥ 2#32 from h2]

theorem add_inv : ∀ (me : Rising) (t : BitVec 32) (me' : Rising) (r : BitVec 8), Rising.Inv me → Rising.add me t = some (me', r) → Rising.Inv me' := by
  intro me t me' r hv h
  obtain ⟨hc, hs⟩ := hv
  have hk : me.count = 0#32 ∨ me.count = 1#32 ∨ 2#32 ≤ me.count := by bv_omega
  rcases hk with h0 | h1 | h2
  · simp [Rising.add, h0, Prooc.set_of_lt] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨by simp, fun i _ hc' => by simp at hc'⟩
  · have hlt : ¬ (2#32 ≤ me.count) := by bv_omega
    simp only [Rising.add, h1] at h
    simp [Prooc.get_of_lt, Prooc.set_of_lt] at h
    split at h
    · obtain ⟨rfl, -⟩ := h
      exact ⟨hc, hs⟩
    · rename_i hn
      obtain ⟨rfl, -⟩ := h
      refine ⟨by simp, fun i hi hc' => ?_⟩
      simp at hc'
      have : i = 0 := by omega
      subst this
      simp
      bv_omega
  · simp [Rising.add, show me.count ≥ 2#32 from h2] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hc, hs⟩

/-- Everything owed. -/
theorem owed : Rising.Owed :=
  { new_safe, new_inv, add_safe, add_inv }

end Proof
end Rising
"""
# Spill's again_safe needs Mark's laws, which the draft does not give: its proof is given (Opener's).
SPILL_PROOF = """import SpillOwed

/-! A meaning red's proof (test_prooc.py, C34): again_safe as Opener's. At the row's mutant meaning (the
bytes of a value given back not checked) it holds; at the true meaning, of 17 of 16 bytes, it fails. -/

namespace Spill
namespace Proof

section
variable {Mark_S : Type} [Mark.ABI Mark_S] [laws_Mark : Mark.Laws Mark_S]
include laws_Mark

theorem new_safe : (Spill.new (Mark_S := Mark_S)).isSome := by
  simp [Spill.new]

theorem new_inv : ∀ (me : Spill), Spill.new (Mark_S := Mark_S) = some me → Spill.Inv (Mark_S := Mark_S) me := by
  intros; simp [Spill.Inv]

theorem again_safe : ∀ (me : Spill) (n : BitVec 64), Spill.Inv (Mark_S := Mark_S) me → (Spill.again (Mark_S := Mark_S) me n).isSome := by
  intros
  have hs := fun (s : Prooc.Bytes) => Mark.Laws.new_s_safe (S := Mark_S) s
  simp_all [Spill.again, Prooc.Bytes.ofArray, Prooc.span, BitVec.lt_def, BitVec.le_def, Option.bind] <;> (try split) <;> (try split at *) <;> grind

theorem again_inv : ∀ (me : Spill) (n : BitVec 64) (me' : Spill) (r : Prooc.Outcome (Unit)), Spill.Inv (Mark_S := Mark_S) me → Spill.again (Mark_S := Mark_S) me n = some (me', r) → Spill.Inv (Mark_S := Mark_S) me' := by
  intros; simp [Spill.Inv]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Spill.Owed :=
  fun Mark_S _ _ => { new_safe := new_safe (Mark_S := Mark_S), new_inv := new_inv (Mark_S := Mark_S), again_safe := again_safe (Mark_S := Mark_S), again_inv := again_inv (Mark_S := Mark_S) }

end Proof
end Spill
"""
STANDS_VIEW = "stands a meaning red: a pointer and its number\n"
SUBARRAY = '#include <cstdint>\n#include "strong/subarray.h"\n'
MEANING = [
    ("A12", "`p[i]` of a view read at its size", "PastView", "pastview.h", meaning("PastView", """  uint32_t last;

public:
  PastView() noexcept : last( 0 ) {}
  bool invariant() const { return true; }
  uint32_t end( const unsigned char* p, uint64_t n ) noexcept
  {
    last = p[n];
    return last;
  }"""), STANDS_VIEW, "PastView"),
    ("A13", "`a[i]` of an array of the class read at its count", "PastArray", "pastarray.h", meaning("PastArray", """  uint32_t a[4];

public:
  PastArray() noexcept : a() {}
  bool invariant() const { return true; }
  uint32_t get( uint32_t i ) const noexcept
  {
    if ( i > 4 ) return 0;
    return a[i];
  }"""), "", "PastArray"),
    ("A14", "`at( i )` of a window read at its size", "PastAt", "pastat.h", meaning("PastAt", """  uint32_t last;

public:
  PastAt() noexcept : last( 0 ) {}
  bool invariant() const { return true; }
  uint32_t end( Strong::subarray<const unsigned char*> data ) noexcept
  {
    last = data.at( data.size() );
    return last;
  }""", SUBARRAY), "", "PastAt"),
    ("A17", "`int - int` that overflows", "Under", "under.h", meaning("Under", """  uint64_t body;

public:
  Under() noexcept : body( 0 ) {}
  bool invariant() const { return true; }
  uint64_t carried( uint64_t n ) noexcept
  {
    int body_len = n - 8;
    int pt_len = body_len - 16;
    body = (uint64_t)pt_len;
    return body;
  }"""), "", "Under"),
    ("A19", "`/` by a value that may be 0", "Share", "share.h", meaning("Share", """  uint32_t last;

public:
  Share() noexcept : last( 0 ) {}
  bool invariant() const { return true; }
  uint32_t per( uint32_t a, uint32_t b ) noexcept
  {
    last = a / b;
    return last;
  }"""), "", "Share"),
    ("A21", "`>>` by a value that may be the width", "Wide", "wide.h", meaning("Wide", """  uint64_t word;

public:
  Wide() noexcept : word( 0 ) {}
  bool invariant() const { return true; }
  uint64_t down( uint64_t n ) const noexcept
  {
    if ( n > 64 ) return 0;
    return word >> n;
  }"""), "", "Wide"),
    ("B8", "text's `f[i]` read at its length", "PastText", "pasttext.h", meaning("PastText", """  std::wstring text;

public:
  PastText() noexcept : text() {}
  bool invariant() const
  {
    if ( !( text.size() <= 8 ) ) return false;
    return true;
  }
  wchar_t at( uint64_t i ) const noexcept
  {
    if ( i > text.size() ) return 0;
    return text[i];
  }""", "#include <cstdint>\n#include <string>\n"), "", "PastText"),
    ("C1", "an element written at the array's count", "PastSet", "pastset.h", meaning("PastSet", """  uint32_t a[4];

public:
  PastSet() noexcept : a() {}
  bool invariant() const { return true; }
  void put( uint32_t i, uint32_t x ) noexcept
  {
    if ( i > 4 ) return;
    a[i] = x;
  }"""), "", "PastSet"),
    ("C27", "a written window's `set` at its size", "past_window", "pastwindow.h", meaning(None, """inline void past_window( Strong::subarray<unsigned char*> to ) noexcept
{
  to.set( to.size(), 1 );
}""", SUBARRAY), "", "past_window"),
    ("D8", "a method of a used class called outside its `pre`", "none_given", "once.h", meaning(None, """#ifndef __cpp_contracts
#define pre( condition )
#endif

namespace Given {

class Once
{
public:
  Once() noexcept : given( false ), v( 0 ) {}
  void give( uint32_t x ) noexcept
  {
    v = x;
    given = true;
  }
  bool any() const noexcept { return given; }
  uint32_t value() const pre( any() ) { return v; }
  bool invariant() const { return true; }

private:
  bool given;
  uint32_t v;
};

inline uint32_t none_given() noexcept
{
  Once once;
  return once.value();
}

}"""), "uses Once\n", "Once none_given"),
    ("C34", "a value given back of 17 of 16 bytes kept (Opener's `again`, let take 17)", "Spill", "spill.h", """#pragma once
#include "made/mark.h"
#include "made/note.h"
#include <cstdint>
#include <stdexcept>
#include "../../trusted/throws.h"
#include <string>

class Spill
{
public:
  Spill() noexcept : last() {}

  const Note again( uint64_t n ) THROWS( std::length_error )
  {
    if ( n > 17 ) {
      throw std::length_error( "16 bytes are kept" );
    }
    Mark mark( last, 8 );
    const Note ret( mark, std::string( last, n ) );
    return ret;
  }

  bool invariant() const { return true; }

private:
  char last[16];
};
""", "uses Mark\nneeds made/note.h Note\n", "Mark Spill", SPILL_PROOF),
    ("D5", "a method that breaks the invariant", "Over", "over.h", meaning("Over", """  uint32_t n;

public:
  Over() noexcept : n( 0 ) {}
  bool invariant() const { return n < 10; }
  void bump() noexcept
  {
    if ( n > 9 ) return;
    n = n + 1;
  }"""), "", "Over"),
    ("D6", "a method that lets in an equal neighbour, where the invariant's loop says less", "Rising", "rising.h", meaning("Rising", """  uint32_t v[2];
  uint32_t count;

public:
  Rising() noexcept : v(), count( 0 ) {}
  bool add( uint32_t t ) noexcept
  {
    if ( count >= 2 ) return false;
    if ( count > 0 && t < v[count - 1] ) return false;
    v[count] = t;
    count = count + 1;
    return true;
  }
  bool invariant() const
  {
    if ( !( count <= 2 ) ) return false;
    for ( uint32_t i = 1; i < count; i++ )
      if ( !( v[i - 1] < v[i] ) ) return false;
    return true;
  }"""), "", "Rising", RISING_PROOF),
]


def meaning_reds():
    out = []
    for row, what, name, file, text, more, klass, *proof in MEANING:
        cls = meaning_class(name, file, text, more, klass)
        if proof:
            cls = both(cls, lambda work, name=name, text=proof[0]: open(os.path.join(work, "proofs", name + "Proof.lean"), "w").write(text))
        out.append(("meaning red %s (true): %s: at the true meaning a statement is not proved" % (row, what), klass, cls, 1,
                    "FAIL: %s: a proof does not hold" % name if proof else "FAIL: %s: 1 statements LEFT by draft.py" % name))
        out.append(("meaning red %s (mutant): %s: at the row's mutant meaning, PROVED (the pin)" % (row, what), klass,
                    both(cls, mutant(row)), 0, "PROVED %s" % name))
    return out


# The Fable review of 2026-12-18 (docs/reviews/2026-12-18-fable-soundness.md; QUEUE items 89 to 95): each
# review case, and one planted beside it of the same class, as files under red/fable-2026-12-18/CASE laid
# over the copy (sample/fable/CASE/, from/, claims/, proofs/). Each was PROVED, or read, on 35ce532; the
# ones read alone (no Lean) in fable_reads, the claims' here.
FABLE = os.path.join(HERE, "red", "fable-2026-12-18")


def fable(case):
    def edit(work):
        shutil.copytree(os.path.join(FABLE, case), work, dirs_exist_ok=True)
    return edit


def one_domain(ns, names, claims):
    """The names' C++ (from/NAME's file, as the case laid it) put in the namespace ns, from/NAME saying so, and
    the claims file of `claims` naming each with it: a case whose claims reason of several names by their
    models is one domain's (since 2026-12-30, the unit is the domain: at file scope each name is a domain of
    one, and the case stopped at "names X, of another domain, which states no laws", before what it plants)."""
    def edit(work):
        for name in names:
            path = os.path.join(work, "from", name)
            lines = open(path).read().split("\n")
            first = lines[0].split()
            assert len(first) in (1, 2) and "::" not in lines[0], lines[0]
            lines[0] = "%s %s %s::%s" % (first[0], first[1] if len(first) == 2 else "class", ns, name)
            open(path, "w").write("\n".join(lines))
            cxx = os.path.join(work, "sample", first[0])
            text = open(cxx).read().split("\n")
            at = next(i for i, line in enumerate(text) if re.match(r"(class|struct|typedef|template|inline)\b", line))
            while at > 0 and (text[at - 1].startswith(("/*", " *", "//")) or text[at - 1].endswith("*/")):
                at -= 1
            open(cxx, "w").write("\n".join(text[:at] + ["namespace %s {" % ns, ""] + text[at:]).rstrip("\n") + "\n\n}\n")
        for of in dict.fromkeys((claims,) + tuple(names)):       # (the case's claims, and each name's own where it has any)
            path = os.path.join(work, "claims", of + ".claims.cpp")
            if not os.path.exists(path):
                continue
            text = open(path).read()
            for name in names:
                text = re.sub(r"(?<![\w:/\"])%s(?=\s*[(<>&*\s])(?![^\n]*\*/)" % re.escape(name), "%s::%s" % (ns, name), text)
            open(path, "w").write(text)
    return edit


# QUEUE items 89 and 90: each claim false in C++ (g++: a value, or a read outside the bytes, or a
# throw, at a round run small does not reach), and its proof, which checked on 35ce532, fails now.
NOT_PROVED = "a HOLDS of claims/%s.claims.cpp is not proved"
RED += [("fable 1 (t3): a zeroed byte ticked in a loop is never 20: was PROVED, false at x = 19; now not proved",
         "zero tick", both(fable("t3"), one_domain("Ticks", ("zero", "tick"), "tick")), 1, NOT_PROVED % "tick"),
        ("fable 1 (t4): a zeroed byte ticked for every number is not 255 after: was PROVED, false; now not proved",
         "zero tick", both(fable("t4"), one_domain("Ticks", ("zero", "tick"), "tick")), 1, NOT_PROVED % "tick"),
        ("fable 1, planted: a cleared byte stepped by 3 beside a lamp (objects made) is never 2: was PROVED, false at x = 85; now not proved",
         "Lamp clear step3", both(fable("p89"), one_domain("Steps", ("Lamp", "clear", "step3"), "step3")), 1, NOT_PROVED % "step3"),
        ("fable 2 (t5): !( a || a throwing pick ): was PROVED, throws at 123456; now not proved",
         "Picky", fable("t5"), 1, NOT_PROVED % "Picky"),
        ("fable 2 (t6): !( i == 100 && b[i] != b[i] ): was PROVED, reads outside at 100; now not proved",
         "zero", fable("t6"), 1, NOT_PROVED % "zero"),
        ("fable 2, planted: !( i != 1000 || b[i] != b[i] ) || i != 1000: was PROVED, reads outside at 1000; now not proved",
         "quick", fable("p90"), 1, NOT_PROVED % "quick"),
        # (the fresh review of QUEUE items 89 to 95, 2026-12-18, construct 1: each PROVED on 95a4d44)
        ("review 1 (c1-allof): a cleared byte stepped by 3 for each x of 0..42 under each lamp is not 2 after: was PROVED, false; now not proved",
         "Lamp clear step3", both(fable("c1"), one_domain("Steps", ("Lamp", "clear", "step3"), "step3")), 1, NOT_PROVED % "step3"),
        ("review 1, planted: a cleared byte stepped by 3 under each of five values is 0 after: was PROVED, false (15); now not proved",
         "Five clear step3", both(fable("p1"), one_domain("Steps", ("Five", "clear", "step3"), "step3")), 1, NOT_PROVED % "step3")]
# The Fable review of 2c30391 (docs/reviews/2026-12-18-fable-soundness-2.md; QUEUE items 97 to 102): each
# review case was PROVED on bc29f3c (its proofs the review's), and is refused now. Finding 1 (QUEUE 97):
# an end whose receive or act says pre( ... ), whose broken-pre steps the network's runs left out.
RED += [("fable2 1 (x3): an end's receive says pre( addr < 100 ): was PROVED, the key known at address 666; now refused",
         "Teller Desk Teller_Desk", fable("x3"), 1, "Desk's receive says pre( ... )"),
        ("fable2 1 (x4): an end's act says pre( count < 255 ): was PROVED, a nonce sealed twice at the 257th; now refused",
         "Sealer Sink Sealer_Sink", fable("x4"), 1, "Sealer's act says pre( ... )"),
        # (finding 1's note, QUEUE 102: a pre of a parameter Lean writes «from» made a model Lean refused)
        ("fable2 note (fc-from): a pre of a parameter named from: was refused by Lean (the model's Decidable); now PROVED",
         "Desk", fable("fc-from"), 0, "PROVED Desk"),
        ("fable2 note, planted: a pre of a parameter named given: now PROVED", "Desk", fable("p102a"), 0, "PROVED Desk"),
        # QUEUE 103, F1 (a): an end's public method beyond its steps that changes it; each PROVED on 1969225, false as g++ builds it
        ("review F1 (r-f1): a sender's public rewind(): was PROVED, act, rewind, act seals nonce 0 twice; now refused",
         "Head Sender Receiver Sender_Receiver", fable("r-f1"), 1, "Sender's rewind, public and not const, changes the end"),
        ("review F1, planted (p103-f1): a receiver's public forget(): was PROVED, a term handed again moves where it replies; now refused",
         "Head Sender Receiver Sender_Receiver", fable("p103-f1"), 1, "Receiver's forget, public and not const, changes the end")]
# The Fable review of 2cf947c (round 3, docs/reviews/2026-12-18-fable-soundness-3.md; QUEUE items 105 to 113)
# and QUEUE item 92: each review case, and one planted beside it of the same class, PROVED on 2cf947c and
# refused (or not proved) now. This block: the files read, the Lean run, and item 92.
RED += [("fable3 q92 (reader-5): ask gives 0 to most, uint64_t, its top 4 bits index 8 bytes: was PROVED (no world gave 2^63 or more); now not proved",
         "Slot", fable("q92"), 1, "FAIL: Slot: a proof does not hold"),
        ("fable3 q92, planted: fetch gives 1 to most, its top 3 bits index 4 bytes: was PROVED; now not proved",
         "Bin", fable("p92"), 1, "FAIL: Bin: a proof does not hold"),
        # finding 11 (QUEUE 112): `#ifdef pre` chose the class read; a build with no flag compiles the other
        ("fable3 11 (ifdef-pre): #ifdef pre around a safe class, #else an unsafe one: was PROVED (g++ with no flag: a write past 4 cells); now refused",
         "Slot", fable("f3-ifdef-pre"), 2, "#ifdef tests pre, a name the prover defines on its command line"),
        ("fable3 11, planted: #ifndef prooc_pre, the unsafe class first: was READ; now refused",
         "Slot", with_env(fable("p3-ifdef-pre"), READ_ONLY="1"), 2, "#ifndef tests prooc_pre, a name the prover defines on its command line"),
        # finding 12: a header `includes` names, read after the prover's prelude, testing its PROOC_INSIDE
        ("fable3 12 (includes-prelude): an includes header's #ifdef PROOC_INSIDE: was PROVED (g++: a write past 256 cells); now refused",
         "Box", fable("f3-includes"), 2, "cfg.h:4: #ifdef tests PROOC_INSIDE, which no file of the program read here defines"),
        ("fable3 12, planted: an includes header's #ifdef NDEBUG: was READ; now refused",
         "Box", with_env(fable("p3-includes"), READ_ONLY="1"), 2, "cfg.h:4: #ifdef tests NDEBUG, which no file of the program read here defines"),
        # finding 13: the file of `outside NAME file FILE`, held to no list
        ("fable3 13 (outside-file): #ifdef __clang__ in the outside file: was PROVED (g++: a write of 288 into 32); now refused",
         "Gather", fable("f3-outside"), 2, "`__clang__`, a name reserved to the compiler"),
        ("fable3 13, planted: #if in the outside file: was READ; now refused",
         "Gather", with_env(fable("p3-outside"), READ_ONLY="1"), 2, "`#if`: a directive not on the list")]
# The Fable review of 2cf947c (round 3; docs/reviews/2026-12-18-fable-soundness-3.md; QUEUE items 105, 110
# and 111): the walk. Each review case was PROVED on 2cf947c (its proofs the review's, read: draft tactics
# and the sample's own), and is refused now; each planted one beside it was read or PROVED there.
RED += [("fable3 1 (C/alias): a reference to an end in an exchange's claim, read as a copy: was PROVED, false at from = 1000; now refused",
         "Head Sender Receiver Sender_Receiver", fable("f3-alias"), 1, "a reference (`Post::Receiver &`)"),
        ("fable3 2 (C/static): a static end in an exchange's claim, read as made each round: was PROVED, false at the 21st; now refused",
         "Head Sender Receiver Sender_Receiver", fable("f3-static"), 1, "a static, extern or thread_local declaration"),
        ("fable3 9 (C/trip): fwrite( \"x\", 1, 4000, stderr ) before an end, of literals alone: was PROVED, reads 4000 bytes of 2; now refused",
         "Trip", fable("f3-trip"), 2, "call expr"),
        ("fable3 9, planted (f3-p110): write( 2, \"the end\\n\", 4000 ) before an end: was read; now refused",
         "Trip", with_env(fable("f3-p110"), READ_ONLY="1"), 2, "call expr"),
        ("fable3 10 (A/copy-ctor): a copy constructor written out, a `default:` in its body: was PROVED, a copy at 1037; now refused",
         "Percent Dial", fable("f3-copy-ctor"), 2, "a copy or move constructor written out"),
        ("fable3 10, planted (f3-p111): a move constructor written out, a `default:` in its body: was read; now refused",
         "Percent", with_env(fable("f3-p111"), READ_ONLY="1"), 2, "a copy or move constructor written out")]


def fable3_walk_reads():
    """QUEUE 105's variants (the Fable review of 2cf947c, findings 1 and 2): each a claim added to the
    sample exchange's claims file, read by exchange_claims.py alone (no Lean). Each was read on 2cf947c;
    each is refused now. The storage classes are refused by the walk alone (claims_reader.held), the
    references by the exchange's reader."""
    real = open(os.path.join(HERE, "claims", "Sender_Receiver.claims.cpp")).read()
    for name, claim, expect in [
            ("a const reference to an end (read as the old end)",
             "Post::Receiver r;\n  const Post::Receiver& q = r;\n  const Strong::Term m = Strong::pub( 1 );\n  r.receive( 1000, m );\n  HOLDS( q.replies_to() == 0 );",
             "a reference (`const Post::Receiver &`)"),
            ("a reference to an end made outside the loop, changed in it (passed the rule for loops)",
             "Post::Sender s;\n  for ( uint64_t i : all<uint64_t>() ) {\n    Post::Sender& z = s;\n    const Strong::Term m = z.act( Strong::pub( i ) );\n    HOLDS( Strong::number( Strong::first( m ) ) != 20 );\n  }",
             "a reference (`Post::Sender &`)"),
            ("a thread_local end (made once)",
             "for ( uint64_t i : all<uint64_t>() ) {\n    thread_local Post::Sender s;\n    const Strong::Term m = s.act( Strong::pub( i ) );\n    HOLDS( Strong::number( Strong::first( m ) ) != 20 );\n  }",
             "a static, extern or thread_local declaration"),
            ("a static term (made once, read as made each round)",
             "for ( uint64_t i : all<uint64_t>() ) {\n    Post::Sender s;\n    static const Strong::Term m = s.act( Strong::pub( i ) );\n    HOLDS( Strong::number( Strong::first( m ) ) == 0 );\n  }",
             "a static, extern or thread_local declaration"),
]:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "Sender_Receiver.claims.cpp")
            open(path, "w").write(real + "\nCLAIM( fable3_variant )\n{\n  %s\n}\n" % claim)
            for m in ("Sender.tree", "Receiver.tree"):
                shutil.copy(os.path.join(HERE, "gen", m), d)
            r = subprocess.run([sys.executable, os.path.join(HERE, "exchange_claims.py"), path, "--ends", "Sender", "Receiver", *ENDS_FILES,
                                "-I" + os.path.join(HERE, "model"), "-I" + os.path.join(HERE, "sample"), "-o", d],
                               capture_output=True, text=True)
            check("fable3 walk: refused: " + name,
                  r.returncode != 0 and "REFUSED" in r.stderr and expect in r.stderr
                  and not os.path.exists(os.path.join(d, "Sender_ReceiverClaimsOwed.lean")),
                  "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))


# The Fable review of 2cf947c (round 3; docs/reviews/2026-12-18-fable-soundness-3.md; QUEUE items 106, 107, 109): the
# ends, and a window given back. Each review case was PROVED on 2cf947c (its proofs the review's), and false as g++ built
# it (a nonce sealed twice; a byte the invariant keeps below 4 written 200); refused now. The planted ones beside them
# are read alone, in others_keep_cases and below (READ_ONLY).
EXCHANGE = "Head Sender Receiver Sender_Receiver"
RED += [("fable3 3 (D/only): an end read under `only`, its rewind() unread: was PROVED, act, rewind, act seals nonce 0 twice; now refused",
         EXCHANGE, fable("f3-only"), 1, "Sender is read under `only`"),
        ("fable3 7 (D/oracle): an end's const stamp( n, t ) sealing with its cipher: was PROVED, nonce 0 sealed twice; now refused",
         EXCHANGE, fable("f3-oracle"), 1, "Sender's stamp, public and not one of its steps"),
        ("fable3 4 (D/atom): an end's act branching on is_pub( given ): was PROVED, a public term sealed under nonce 0 twice; now refused",
         EXCHANGE, fable("f3-atom"), 1, "Sender's act asks is_pub of what its user hands it"),
        ("fable3 8 (D/winout): a method giving back a window that may be written of the class's own byte: was PROVED, "
         "the byte written 200, read past four; now refused", "Slot", fable("f3-winout"), 2, "a method that gives back a window that may be written"),
        ("fable3 8 (D/window): an end's raw() giving back a written window of its own bytes: was read; now refused",
         "Head Sender", with_env(fable("f3-window"), READ_ONLY="1"), 2, "a method that gives back a window that may be written"),
        ("fable3 8, planted: a table's row() giving back a written window of its four cells: was read; now refused",
         "Table", with_env(fable("f3-p-winout"), READ_ONLY="1"), 2, "a method that gives back a window that may be written")]
# The fresh review of the fixes (2026-12-18, after 8c864b4; F1, F2): a name a conditional tests, #undef'd
# under __cpp_contracts, or #defined after its test. Each review case PROVED on 8c864b4 (its proofs draft.py's,
# read), false as g++ builds it (-fcontracts; -DNARROW_WORD): the value kept cut to 32 bits; refused now.
RED += [("fable3 r1 (undef under __cpp_contracts): a name #defined, #undef'd where the compiler has contracts, then tested: "
         "was PROVED (g++ -fcontracts: what is kept cut to 32 bits); now refused", "Wide", fable("f3r-undef"), 2, "#undef WIDE_WORD"),
        ("fable3 r1, planted: a name #defined, #undef'd, then tested: was read; now refused",
         "Wide", with_env(fable("p3r-undef"), READ_ONLY="1"), 2, "#undef WIDE_WORD"),
        # (loosened after the gate's narrow run, the accepted case "a #define continued": an #undef of a name no
        # conditional tests is read, since Clang and g++ meet it at one place of one text; under __cpp_contracts,
        # where they need not, an #undef only of pre, post or a flag, as this planted case holds. Tightened
        # 2026-12-19: that sentence is true only of a name the program's own files #define; an #undef of a system
        # header's name changes what the name means with no conditional near it, and is refused: fable4 2)
        ("fable3 r1, planted: #undef of a name no conditional tests, under __cpp_contracts: was read; now refused",
         "Wide", with_env(fable("p3r-undef2"), READ_ONLY="1"), 2, "in a conditional on __cpp_contracts"),
        ("fable3 r2 (defined after its test): #ifdef NARROW_WORD before its #define: was PROVED (g++ -DNARROW_WORD: cut to "
         "32 bits); now refused (by its #undef, which hid g++'s warning; the planted one by the order)", "Wide", fable("f3r-late"), 2,
         "#undef NARROW_WORD"),
        ("fable3 r2, planted: #ifndef NARROW_WORD before its #define: was read; now refused",
         "Wide", with_env(fable("p3r-late"), READ_ONLY="1"), 2, "which this file does not #define, outside a conditional, before the test")]
# The Fable review of ba540b1 (round 4, docs/reviews/2026-12-19-soundness-4.md; QUEUE items 120, 121 and 125 to
# 128): each review case, and one planted beside it, as files under red/fable-2026-12-19/CASE laid over the copy.
# Each review case was PROVED on 59f2a2b (its proofs the review's), and false as g++ built it; refused now. The
# planted ones are read alone (FABLE4_READS, no Lean).
FABLE4 = os.path.join(HERE, "red", "fable-2026-12-19")


def fable4(case):
    def edit(work):
        shutil.copytree(os.path.join(FABLE4, case), work, dirs_exist_ok=True)
    return edit


RED += [("fable4 9 (if-init): `if ( past( i ); keyed( key ) )` read as if ( past ) keyed else then: was PROVED (g++: a write at "
         "600 of 4); now refused", "Slot", fable4("r4-if-init"), 2, "are `if ( # ; # ) #`, not `if ( #condition ) #then ;?`"),
        ("fable4 7 (for-init): an exchange's claim, a range-for's init-statement (a receive) read by nothing: was PROVED, "
         "false at from = 1000; now refused", "Head Sender Receiver Sender_Receiver", fable4("r4-for-init"), 1,
         "are `for ( r . receive ( 1000 , m ) ; # # ) #`, not `for ( #variable #range ) #body ;?`"),
        # findings 2 and 10 (QUEUE 120, 128): the text read against the text where it stands
        ("fable4 2 (undef): #undef UINT8_MAX, then the program's own constant of that name, read as <cstdint>'s 255: was PROVED "
         "(g++: a write at 600 of 256); now refused", "Cap", fable4("r4-undef"), 2,
         "#undef UINT8_MAX, a name no file of the program read here #defines"),
        ("fable4 2 (macro): the program's own constant UINT8_MAX in a file that does not include <cstdint>, read as its macro: "
         "was PROVED (g++: a write at 600 of 256); now refused", "Cap", fable4("r4-macro"), 2,
         "the macro UINT8_MAX is expanded in the text read (a system header's, behind the prover's own headers) and not where it stands"),
        ("fable4 3 (view): a view of the object's own a handed to a method that writes a and reads the view: was PROVED "
         "(g++: an index of 200 into 4); now refused", "T", fable4("r4-view"), 2,
         "a view of this object's own `a` handed to 'pick', which names `a` itself"),
        # (its copy by Strong::copy since 2026-12-19: the library's memcpy of n bytes from a view is refused earlier, QUEUE 141)
        ("fable4 3 (overlap): a view of the object's own a handed to a method that memcpys it into a: was PROVED (ASan: "
         "memcpy-param-overlap); now refused", "T", fable4("r4-overlap"), 2,
         "a view of this object's own `a` handed to 'take', which names `a` itself"),
        # plausible 6: the byte view by its declaration, not its spelling
        ("fable4 plausible 6 (bytes): a class of the program's own named Bytes, its at() reading 4096 past: was PROVED, read as "
         "the prover's view; now read as the class it is, and refused", "Peek", fable4("r4-bytes"), 2,
         "the type 'const unsigned char *' is not one the model knows exactly"),
        # finding 8 (QUEUE 126): an object made in a claim is owed to be given
        ("fable4 8 (ctor-throws): a constructor that throws at 1000, made in a claim of every number: was PROVED (the model's "
         "`some .thrown` taken for an object made); now not proved", "Lot", fable4("r4-ctor-throws"), 1, NOT_PROVED % "Lot"),
        ("fable4 8, planted: a constructor that throws at 70000: was PROVED; now not proved", "Lot", fable4("p4-ctor-throws"), 1, NOT_PROVED % "Lot"),
        ("fable4 10 (uncompiled): a file Clang rejects and g++ accepts, its namespace's own uint8_t of 32 bits read as <cstdint>'s: "
         "was PROVED, unpaired (g++: a write at 600 of 256); now refused", "Cap", fable4("r4-uncompiled"), 2,
         "the text read brings a uint8_t that is not the one the class reads where it stands")]
# (what, classes, case, READ_ONLY, exit, expected)
FABLE4_READS = [
    ("2, planted: the program's own constant SIZE_MAX, read as <cstdint>'s macro", "Cap", "p4-macro", "1", 2,
     "the macro SIZE_MAX is expanded in the text read (a system header's, behind the prover's own headers) and not where it stands"),
    ("3, planted: the write of the array in a method the callee calls", "T", "p4-view", "1", 2,
     "a view of this object's own `a` handed to 'pick', which names `a` itself (in 'mark', which it calls)"),
    ("plausible 6, planted: a class named Bytes of model/bytes.h, beside a model class", "Peek", "p4-bytes", "1", 2,
     "the type 'const unsigned char *' is not one the model knows exactly"),
    ("3, guard: a view of the object's own a handed to a method that never names a: read", "T", "p4-view-apart", "1", 0, "READ T"),
    ("10, planted: a file whose first include is of nothing, its namespace's own uint16_t of 64 bits", "Cap", "p4-uncompiled", "1", 2,
     "the text read brings a uint16_t that is not the one the class reads where it stands"),
    ("9, planted: `if ( uint32_t k = key; past( i ) )`, the init a declaration", "Slot", "p4-if-init", "1", 2,
     "are `if ( # # ) #`, not `if ( #condition ) #then ;?`"),
    ("7, planted (plausible 4): a class's claim, a range-for's init-statement (a setLimit)", "Gauge", "p4-for-init", "claims", 1,
     "are `for ( gauge . setLimit ( 1000 ) ; # # ) #`, not `for ( #variable #range ) #body ;?`"),
]


COPY_RUN = """#include "made/inbox.h"
int main()
{
  Strong::Inbox in;
  in.keep( nullptr, Strong::Length( 0 ) );
  return (int) in.at( 0 );
}
"""


def copy_masked():
    """Strong::copy (trusted/copy.h) against the library's memcpy, run: Inbox as it is, handed no bytes at a null
    pointer, ends clean under the sanitizer; with the raw call put back, the sanitizer says what the reader's
    refusal is of (the red case of RED beside Inbox's). And the constant above 0 from a view, and the raw call
    with a constant 0, read and refused."""
    with tempfile.TemporaryDirectory() as d:
        for what, raw in (("Strong::copy", False), ("memcpy", True)):
            sample = os.path.join(d, what.replace(":", ""), "sample")
            shutil.copytree(os.path.join(HERE, "sample"), sample, symlinks=False)
            if raw:
                replace("made/inbox.h", "Strong::copy( held, p, n.number() );", "memcpy( held, p, n.number() );")(sample)
            cpp = os.path.join(d, "run.cpp")
            open(cpp, "w").write(COPY_RUN)
            exe = os.path.join(d, "run")
            built = subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                                    "-I" + sample, "-I" + os.path.join(HERE, "trusted"), cpp, "-o", exe], capture_output=True, text=True)
            ran = subprocess.run([exe], capture_output=True, text=True) if built.returncode == 0 else None
            out = built.stderr + (ran.stderr if ran else "")
            if raw:
                check("copy: Inbox with the library's memcpy, handed no bytes at a null pointer: the sanitizer stops it",
                      ran is not None and ran.returncode != 0 and "null pointer passed as argument 2" in out, out.strip()[-300:])
            else:
                check("copy: Inbox as it is (Strong::copy), handed no bytes at a null pointer: clean under the sanitizer",
                      ran is not None and ran.returncode == 0 and out.strip() == "", out.strip()[-300:])
    # a Strong::copy of the program's own, of the same name and parameters (Clang's same name for it), in a header
    # `includes` names: not the prover's (READ on 0726696, this branch's first commit, as the trusted copy; now no call the reader knows)
    def twin(work):
        replace("sample/made/inbox.h", '#include "strong/copy.h"\n', '#include "twin.h"\n')(work)
        open(os.path.join(work, "sample", "made", "twin.h"), "w").write(
            "#pragma once\n#include <cstddef>\n#include <cstring>\nnamespace Strong { inline void copy( void* to, const void* from, "
            "std::size_t n ) noexcept { std::memcpy( to, from, n + 1 ); } }\n")
        open(os.path.join(work, "from", "Inbox"), "a").write("includes made/twin.h\n")
    got, out = prove(with_env(twin, READ_ONLY="1"), "bounded_of Inbox")
    check("copy: a Strong::copy of the program's own, that copies one byte more: not the prover's, refused", got == 2 and "call expr" in out,
          "(exit %d) %s" % (got, out.strip()[-300:]))
    got, out = prove(with_env(replace("sample/made/inbox.h", "Strong::copy( held, p, n.number() );", "memcpy( held, p, 0 );"), READ_ONLY="1"), "bounded_of Inbox")
    check("copy: the library's memcpy of 0 bytes written out, from a view: refused", got == 2 and "a memcpy of a number of bytes that may be 0" in out,
          "(exit %d) %s" % (got, out.strip()[-300:]))
    got, out = prove(with_env(replace("sample/made/inbox.h", "Strong::copy( held, p, n.number() );", "memcpy( held, p, 64 );"), READ_ONLY="1"), "bounded_of Inbox")
    check("copy: the library's memcpy of 64 bytes written out, from a view: read, as it was", got == 0 and "READ Inbox" in out,
          "(exit %d) %s" % (got, out.strip()[-300:]))


def fable4_reads():
    """QUEUE items 120, 121 and 125 to 128 (FABLE4_READS): each refused now, before Lean."""
    for what, klass, case, ro, code, expect in FABLE4_READS:
        got, out = prove(with_env(fable4(case), READ_ONLY=ro), klass)
        check("fable4 %s: refused" % what, got == code and expect in out, "(exit %d) %s" % (got, out.strip()[-300:]))
    # plausible 2: a text field assigned a range of itself (read on 59f2a2b as the text from its second element on)
    got, out = prove(with_env(replace("sample/closed/tags.h", "last.assign( tag.begin() + 1, tag.end() );",
                                      "tag.assign( tag.begin() + 1, tag.end() );"), READ_ONLY="1"), "Tags")
    # plausible 12: a path with a quotation mark, as a Lean string of gen/Reading/COwed.lean (was written as it is)
    import reading
    check("fable4 plausible 12: a path with a quotation mark or a backslash is one Lean string",
          reading.lean_list(['@/a/q"x/c\\d.h:54', "n"]) == '["@/a/q\\"x/c\\\\d.h:54", "n"]', reading.lean_list(['@/a/q"x/c\\d.h:54', "n"]))
    check("fable4 plausible 2, planted: text assigned from a range of itself: refused", got == 2 and "text assigned from itself" in out,
          "(exit %d) %s" % (got, out.strip()[-300:]))


# A statement's parts (statement.py; QUEUE 125 and 127): each statement, alone in a function's body, and its
# parts by name as the source's text; or the words of its refusal. (the statement, its kind, its parts or why not)
STATEMENTS = [
    ("if ( s.f( k ) ) k = 1; else k = 2;", "IF_STMT", {"condition": "s.f( k )", "then": "k = 1", "else": "k = 2"}),
    ("if ( s.f( k ) ) { k = 1; }", "IF_STMT", {"condition": "s.f( k )", "then": "{ k = 1; }"}),
    ("if ( s.f( k ); s.g( k ) ) { k = 1; }", "IF_STMT", "are `if ( # ; # ) #`"),       # (three children, as an if with an else)
    ("if ( int q = 1; s.g( q ) ) { k = 1; }", "IF_STMT", "are `if ( # # ) #`"),
    ("if ( s.f( k ); s.g( k ) ) { k = 1; } else { k = 2; }", "IF_STMT", "are `if ( # ; # ) # else #`"),
    ("if ( int q = k ) { k = q; }", "IF_STMT", "a part with no words of its own"),
    ("if constexpr ( sizeof( int ) == 4 ) { k = 1; }", "IF_STMT", "are `if constexpr ( # ) #`"),
    ("while ( k < 3 ) k++;", "WHILE_STMT", {"condition": "k < 3", "body": "k++"}),
    ("while ( int q = k ) { k = q - 1; }", "WHILE_STMT", "a part with no words of its own"),
    ("for ( uint32_t n : all() ) { k += n; }", "CXX_FOR_RANGE_STMT", {"variable": "uint32_t n :", "range": "all()", "body": "{ k += n; }"}),
    ("for ( s.f( 1 ); uint32_t n : all() ) { k += n; }", "CXX_FOR_RANGE_STMT", "are `for ( s . f ( 1 ) ; # # ) #`"),     # (the init has no cursor)
    ("for ( int i = 0, j = 1; i < k; i++ ) k--;", "FOR_STMT", {"init": "int i = 0, j = 1;", "condition": "i < k", "step": "i++", "body": "k--"}),
    ("for ( k = 0; k < 3; k++ ) { }", "FOR_STMT", {"init": "k = 0", "condition": "k < 3", "step": "k++", "body": "{ }"}),
    ("for ( ; k < 3; ) k++;", "FOR_STMT", {"init": None, "condition": "k < 3", "step": None, "body": "k++"}),
    ("for ( k = 0; ; k++ ) break;", "FOR_STMT", {"init": "k = 0", "condition": None, "step": "k++", "body": "break"}),
    ("for ( ; ; k++ ) break;", "FOR_STMT", {"init": None, "condition": None, "step": "k++", "body": "break"}),
    ("for ( ; k++; ) break;", "FOR_STMT", {"init": None, "condition": "k++", "step": None, "body": "break"}),
    ("for ( int q = k; int r = q; q-- ) k = r;", "FOR_STMT", "a part with no words of its own"),
    ("uint32_t a = 1, b = 2;", "DECL_STMT", {"declarations": ["uint32_t a = 1", "b = 2"]}),
    ("uint32_t a = 1, *b = &a;", "DECL_STMT", "are `# , * # ;`"),
    ("{ k = 1; ; s.f( k ); }", "COMPOUND_STMT", {"statements": ["k = 1", ";", "s.f( k )"]}),
    ("return;", "RETURN_STMT", {}),
    ("switch ( s.f( k ); k ) { default: break; }", "SWITCH_STMT", "a kind with no shape listed (SWITCH_STMT)"),
    ("do { k++; } while ( k < 9 );", "DO_STMT", "a kind with no shape listed (DO_STMT)"),
    ("try { k++; } catch ( ... ) { }", "CXX_TRY_STMT", "a kind with no shape listed (CXX_TRY_STMT)"),
]


def statement_cases():
    """statement.py in small parts (STATEMENTS), and the README's table as its lists are. No Lean."""
    import clang.cindex as ci
    import clang_edge
    import statement
    readme = open(os.path.join(HERE, "README.md"), encoding="utf-8").read()
    table = subprocess.run([sys.executable, os.path.join(HERE, "statement.py"), "--table"], capture_output=True, text=True).stdout
    check("statement: prover/README.md shows the shapes as statement.py holds them (statement.py --table)", table and table in readme,
          "README.md, *What a file read may be written with*: paste `python prover/statement.py --table`")
    clang_edge.configure_libclang()
    head = ("#include <cstdint>\nstruct S { bool f( int ); bool g( int ); };\nstruct V { const uint32_t* begin() const; "
            "const uint32_t* end() const; };\nV all();\nvoid h( S& s, int k )\n{\n")
    for text, kind, want in STATEMENTS:
        src = head + text + "\n}\n"
        tu = ci.Index.create().parse("statement_case.cpp", args=["-std=c++20"] + clang_edge.builtin_args(), unsaved_files=[("statement_case.cpp", src)])
        fn = [c for c in tu.cursor.get_children() if c.spelling == "h"][0]
        c = next((x for x in fn.walk_preorder() if x.kind.name == kind and x.extent.start.offset >= len(head)), None)

        def said(x):
            return None if x is None else [said(y) for y in x] if isinstance(x, list) else src[x.extent.start.offset:x.extent.end.offset]
        try:
            got = {n: said(x) for n, x in statement.parts(c).items()} if c is not None else "(not parsed as %s)" % kind
        except statement.Unread as e:
            got = str(e)
        check("statement: `%s`: %s" % (text, "its parts by name" if isinstance(want, dict) else "refused"),
              got == want if isinstance(want, dict) else isinstance(got, str) and want in got, repr(got)[:300])


RED += meaning_reds() + [
    # D16: a part's invariant cannot be broken from the whole (its state is private, changed by its own
    # proved methods alone), so no class reaches the case; the pin is the other way: with the parts'
    # invariants left out of the whole's, what the whole's proof rests on is gone, and it fails.
    ("meaning red D16 (mutant): the invariant of a class with parts, the parts' own left out: Station's proof fails", "Water Tray Station",
     mutant("D16"), 1, "FAIL: Station: a proof does not hold"),
]


# The unit is the domain (slice 1, 2026-12-30; prove.sh, DOMAIN_ALONE; CLAUDE.md, *The unit is the domain*; the owner:
# "checks should not be allowed outside a domain as a lint; it should be a constraint."). Jar and fits are one
# domain, the namespace Jars; pour is outside it. Each class's Lean runs where only its domain, the laws of what
# it uses from outside, and the library are. Seen without the switch, 2026-12-30: the Gauge import PROVED (the
# list allows a class proved before it in the run); the JarModel import refused only afterwards, by the audit.
def replace_each(rel, old, new):
    """As replace, of every place `old` stands (one at least)."""
    def edit(work):
        path = os.path.join(work, rel)
        text = open(path).read()
        assert old in text, (rel, old)
        open(path, "w").write(text.replace(old, new))
    return edit


def spy_of_another_namespace(work):
    """The independent review of 2026-12-30, 1: `Jars::Spy` matched a class in `Evil::Jars` by its innermost
    namespace, so Spy joined the domain Jars and its claim of a Jar was PROVED from Jar's model."""
    open(os.path.join(work, "sample", "set", "spy.h"), "w").write(
        "#pragma once\n#include <cstdint>\nnamespace Evil {\nnamespace Jars {\n\nclass Spy {\npublic:\n  Spy() noexcept\n  {\n    n = 0;\n  }\n"
        "  uint32_t get() const noexcept\n  {\n    return n;\n  }\n  bool invariant() const\n  {\n    return true;\n  }\nprivate:\n  uint32_t n;\n};\n\n}\n}\n")
    open(os.path.join(work, "from", "Spy"), "w").write("set/spy.h class Jars::Spy\n")


def writes_in_the_stage(work):
    """The independent review of 2026-12-30, 2: what a proof is checked against was hashed in build/, which
    Lean no longer reads. Here Lean's own wrapper, in the directory Lean runs in, adds a byte to JarOwed's
    compiled file before the proof is read (a proof cannot under the seal; unsealed only the list stands before it)."""
    path = os.path.join(work, "lean.sh")
    lines = open(path).read().split("\n")
    assert lines[0].startswith("#!"), lines[0]
    lines.insert(1, 'case "$*" in *proofs/JarProof.lean*) printf x >> build/JarOwed.olean ;; esac')
    open(path, "w").write("\n".join(lines))


def writes_in_the_stage_after_a_hit(work):
    """The same, where the store (PROOF_STORE) already keeps Jar's verdicts, of a run before lean.sh was changed:
    the key holds lean.sh, so that verdict is not this run's (2026-12-31: it was taken, and the run said PROVED)."""
    store = os.path.join(os.path.dirname(work), "store")
    os.makedirs(store)
    env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), PROOF_STORE=store, PROOF_CACHE="on")
    r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "fits", "Jar"], capture_output=True, text=True, env=env)
    assert r.returncode == 0 and "ALONE Jar" in r.stdout, (r.stdout + r.stderr)[-400:]
    shutil.rmtree(os.path.join(work, "build"))
    writes_in_the_stage(work)
    writes_in_the_stage_after_a_hit.env = {"PROOF_STORE": store, "PROOF_CACHE": "on"}


def replace_first(rel, old, new):
    """As replace, of the first place `old` stands (one at least)."""
    def edit(work):
        path = os.path.join(work, rel)
        text = open(path).read()
        assert old in text, (rel, old)
        open(path, "w").write(text.replace(old, new, 1))
    return edit


# Another domain's value is opaque, wherever it stands (REQ19/DOM-5; docs/STRONG_DOMAINS.md; sample/lent). Keg
# is the domain Kegs; holds (Sight) is lent a keg to read and states laws in Kegs's word; serves (Bar) uses
# both; pull (Tap) is lent a keg to change; pair (Shift) lends its keg on to pull. Each is proved where of
# the others only their laws are. Each red case was seen red, 2026-12-30.
RED += [("REQ19/DOM-5: as it is, serves, a user of holds, which is lent a keg to read: proved where of Keg and holds only their laws are", "Keg holds serves",
         lambda work: None, 0,
         "ALONE serves: its Lean, audit and kernel ran where only these were: the domain Bar (serves), in full; the laws alone of Keg holds; and the prover's library"),
        ("REQ19/DOM-5: as it is, pair, a user of pull, which changes the keg it is lent: proved where of Keg and pull only their laws are", "Keg pull pair",
         lambda work: None, 0,
         "ALONE pair: its Lean, audit and kernel ran where only these were: the domain Shift (pair), in full; the laws alone of Keg pull; and the prover's library"),
        ("REQ19/DOM-5: the proof of holds, lent a keg, imports Keg's model: no such file", "Keg holds",
         replace("proofs/holdsProof.lean", "import holdsOwed\n", "import holdsOwed\nimport KegModel\n"), 1,
         "unknown module prefix 'KegModel'"),
        ("REQ19/DOM-5: the proof of serves, a user of holds, imports Keg's model to know what holds says of a keg: no such file", "Keg holds serves",
         replace("proofs/servesProof.lean", "import servesOwed\n", "import servesOwed\nimport KegModel\n"), 1,
         "unknown module prefix 'KegModel'"),
        ("REQ19/DOM-5: the proof of pair imports pull's model to know what the keg answers after a pull: no such file", "Keg pull pair",
         replace("proofs/pairProof.lean", "import pairOwed\n", "import pairOwed\nimport pullModel\n"), 1,
         "unknown module prefix 'pullModel'"),
        ("REQ19/DOM-5: a law of holds names the keg's field, not a word of Kegs's ABI: C++ refuses it (private)", "Keg holds",
         replace_first("claims/holds.claims.cpp", "t.level()", "t.ml"), 1,
         "claims/holds.claims.cpp does not compile"),
        ("REQ19/DOM-5: holds keeps the keg it is lent, by a reference of its own", "Keg holds",
         replace("sample/lent/holds.h", "  return ml <= keg.level();", "  const Kegs::Keg& kept = keg;\n  return ml <= kept.level();"), 2,
         "a reference that is not a parameter"),
        ("REQ19/DOM-5: pull takes the address of the keg it is lent", "Keg pull",
         replace("sample/lent/pull.h", "  keg.draw( 250 );", "  Kegs::Keg* kept = &keg;\n  kept->draw( 250 );"), 2,
         "the address of 'keg', which is lent for this call"),
        ("REQ19/DOM-5: pull replaces the keg it is lent by assignment, not by Kegs's own operations: said as that", "Keg pull",
         replace("sample/lent/pull.h", "  keg.draw( 250 );", "  keg = Kegs::Keg();"), 2,
         "a value of another class ('keg') assigned whole"),
        ("REQ19/DOM-5: pull draws from the keg it is lent without showing what draw expects: its proof does not hold", "Keg pull",
         replace("sample/lent/pull.h", "  if ( keg.level() < 250 ) return false;\n", ""), 1,
         "FAIL: pull: a proof does not hold (proofs/pullProof.lean)"),
        ("REQ19/DOM-5: Keg and holds name each other (Keg says `uses holds` too): refused, saying so", "Keg holds",
         replace("from/Keg", "laws\n", "laws\nuses holds\n"), 1,
         "FAIL: Keg and holds name each other"),
        ("REQ19/DOM-5: Keg and holds name each other, holds named first: refused, saying so", "holds Keg",
         replace("from/Keg", "laws\n", "laws\nuses holds\n"), 1,
         "FAIL: holds and Keg name each other"),
        ("REQ19/DOM-5: pair uses pull, whose ABI is lent a keg, and does not say `uses Keg`: refused where it is read (its text names Kegs)", "Keg pull pair",
         replace("from/pair", "uses Keg\n", ""), 2,
         "use of undeclared identifier 'Kegs'"),
        ("REQ19/DOM-5: pair claims the keg holds at most 1500 ml after two pulls, which Tap's laws do not give", "Keg pull pair",
         replace_each("claims/pair.claims.cpp", "t.level() <= 1750", "t.level() <= 1500"), 1,
         "FAIL: pair"),
        ]


# A part of another domain, and a class of the same domain that has such a class as a part (REQ19/DOM-5, *A part*;
# docs/QUEUE.md item 159): Stock::Bay has a keg, of the domain Kegs, so its model is over a keg's state (`Bay Keg_S`);
# Stock::Aisle has a bay, of its own domain, so its model is over a keg's state too. That state is carried wherever
# either's type is named: what is owed, a claim of every one (all<D>()), the container's model, its laws.
def state_dropped(work):
    """The generator made to name a model that is over its parts' states by its name alone, as it did
    wherever another file named one until 2026-12-31."""
    replace("cxxtypes.py", '    return laws_var(name) or ("(%s %s)" % (name, " ".join(dom_type(u) for u in states)) if states else name)',
            '    return laws_var(name) or name')(work)


RED += [("REQ19/DOM-5: as it is, Aisle, which has a bay of its own domain, which has a keg of another: proved, with its claim of every aisle, where of Keg only its laws are", "Keg Bay Aisle",
         lambda work: None, 0,
         "ALONE Aisle: its Lean, audit and kernel ran where only these were: the domain Stock (Bay Aisle), in full; the laws alone of Keg; and the prover's library"),
        ("REQ19/DOM-5: the proof of Bay, which has a keg as a part, imports Keg's model: no such file", "Keg Bay",
         replace("proofs/BayProof.lean", "import BayOwed\n", "import BayOwed\nimport KegModel\n"), 1,
         "unknown module prefix 'KegModel'"),
        ("REQ19/DOM-5: the proof of Aisle uses of its bay's keg a fact Kegs's laws do not state (a new keg is full)", "Keg Bay Aisle",
         replace("proofs/AisleProof.lean", "  simp [Aisle.new, hb]\n", "  have full := laws_Keg.new_is_full\n  simp [Aisle.new, hb]\n"), 1,
         "FAIL: Aisle: a proof does not hold"),
        ("REQ19/DOM-5: Bay claims of every bay that it is full, not refilled: Kegs's laws do not give it, and the run finds one that is not", "Keg Bay",
         replace("claims/Bay.claims.cpp", "    s.refill();\n", ""), 1,
         "FAIL: Bay: a HOLDS of claims/Bay.claims.cpp is not proved"),
        ("REQ19/DOM-5: Aisle has a bay, whose state is over a keg's, and does not say `uses Keg`: refused where it is read (its text names Kegs)", "Keg Bay Aisle",
         replace("from/Aisle", "uses Keg\n", ""), 2,
         "use of undeclared identifier 'Kegs'"),
        ("REQ19/DOM-5: the generator names a model over its parts' states by its name alone: what it writes of Bay does not compile", "Keg Bay",
         state_dropped, 1,
         "(Bay : Type → Type)"),
        ]


# An exchange whose ends are over another domain's state (REQ19/DOM-5; docs/QUEUE.md item 159): Stock::Asker and
# Stock::Teller each have a bay, of their own domain, which has a keg, of the domain Kegs. Each end is an end of every
# state of a keg (exchange.given), and what is claimed of the exchange is owed of every one that keeps Kegs's laws
# (exchange_claims.py), and proved where of a keg only those laws are.
def end_bare(work):
    """The generator made to name an end's state by its name alone, where it is over a part's state."""
    replace("exchange.py", "        return k.lt, given_binders(k.name), k.ga", "        return k.name, given_binders(k.name), k.ga")(work)


def wire_bare(work):
    """The generator made to name a wire end's state by its name alone, where it is over a part's state."""
    replace("exchange.py", "    return (\"\"\"def wire%(C)s%(gb)s : Network.Wire %(t)s where", "    return (\"\"\"def wire%(C)s%(gb)s : Network.Wire %(c)s where")(work)


def head_lost(work):
    """Teller answers with a number its head, one byte, cannot hold (258: the byte written is 2): the datagram it
    sends is not, read through the codec, the term its `receive` gives. The claim and the proof say 258 with it, so
    that all else holds: what is left unproved is that the head is the whole number (teller_answers)."""
    replace("sample/lent/teller.h", "Strong::pair( Strong::pub( 2 )", "Strong::pair( Strong::pub( 258 )")(work)
    replace("claims/Asker_Teller.claims.cpp", "Strong::pair( Strong::pub( 2 )", "Strong::pair( Strong::pub( 258 )")(work)
    replace_each("proofs/Asker_TellerClaimsProof.lean", "Network.Ops.pub 2#64", "Network.Ops.pub 258#64")(work)
    replace_each("proofs/Asker_TellerClaimsProof.lean", "Network.Ops.pub (2#64)", "Network.Ops.pub (258#64)")(work)
    replace("proofs/Asker_TellerClaimsProof.lean", "exact ⟨2#64, _, h.2.symm, by decide⟩", "exact ⟨258#64, _, h.2.symm, by decide⟩")(work)


def same_start(work):
    """A claim that the two ends, each made, hold the same: true run small (each keg made is full, keg.h), and
    nothing relates the two ends' kegs but what they send. With ONE state of a keg over both ends it was PROVED, by
    simp, both made by the one `Keg.ABI.new` (the codec's review, same-start, 2026-12-31; at 2bffb66: PROVED, 3
    HOLDS in 3 claims). Asker is given `level`, and its proof the two statements of it."""
    replace("sample/lent/asker.h", "  bool invariant() const { return true; }", "  uint32_t level() const noexcept { return bay.level(); }\n\n  bool invariant() const { return true; }")(work)
    replace("claims/Asker_Teller.claims.cpp", "/* And it works:", "CLAIM( the_two_start_alike )\n{\n  Stock::Asker a;\n  Stock::Teller t;\n  HOLDS( a.level() == t.level() );\n}\n\n/* And it works:")(work)
    replace("proofs/AskerProof.lean", "\nend\n\n/-- Everything owed", """
theorem level_safe : ∀ (me : (Asker Keg_S)), Asker.Inv (Keg_S := Keg_S) me → (Asker.level (Keg_S := Keg_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe _ h.1)
  simp [Asker.level, hv]

theorem level_same : ∀ (me : (Asker Keg_S)) (me' : (Asker Keg_S)) (r : BitVec 32), Asker.level (Keg_S := Keg_S) me = some (me', r) → me' = me := by
  intro me me' r h
  cases hv : Bay.level (Keg_S := Keg_S) me.bay with
  | none => simp [Asker.level, hv] at h
  | some v => simp [Asker.level, hv] at h; exact h.1.symm

end

/-- Everything owed""")(work)
    replace("proofs/AskerProof.lean", "last_same := last_same (Keg_S := Keg_S) }", "last_same := last_same (Keg_S := Keg_S), level_safe := level_safe (Keg_S := Keg_S), level_same := level_same (Keg_S := Keg_S) }")(work)
    replace("proofs/Asker_TellerClaimsProof.lean", "\nend\n\n/-- Everything owed, of every implementation of what the ends use", """
theorem the_two_start_alike :
    Network.After (Asker.new (Keg_S := Keg_A)) fun «a» =>
      Network.After (Teller.new (Keg_S := Keg_B)) fun «t» =>
      Network.Holds (((Asker.«level» (Keg_S := Keg_A) «a»).map (·.2)) >>= fun «·1» => (((Teller.«level» (Keg_S := Keg_B) «t»).map (·.2)) >>= fun «·2» => some ((«·1» = «·2»)))) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_A))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe b (Bay.Proof.new_inv b hb))
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_B))
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe c (Bay.Proof.new_inv c hc))
  simp [Network.After, Network.Holds, Asker.new, Teller.new, Asker.raw, Teller.raw, hb, hc, Asker.level, Teller.level, hv, hu]

end

/-- Everything owed, of every implementation of what the ends use""")(work)
    replace("proofs/Asker_TellerClaimsProof.lean", "«what_is_asked_is_answered» := what_is_asked_is_answered (Keg_A := Keg_A) (Keg_B := Keg_B) }",
            "«what_is_asked_is_answered» := what_is_asked_is_answered (Keg_A := Keg_A) (Keg_B := Keg_B), «the_two_start_alike» := the_two_start_alike (Keg_A := Keg_A) (Keg_B := Keg_B) }")(work)


def new_teller_full(work):
    """A claim that a teller made has a full bay: true of the C++ (a keg made is full, keg.h), and no law of Kegs
    says it; its proof takes it as a law."""
    replace("claims/Asker_Teller.claims.cpp", "/* And it works:", "CLAIM( a_teller_made_is_full )\n{\n  Stock::Teller t;\n  HOLDS( t.level() == 2000 );\n}\n\n/* And it works:")(work)
    replace("proofs/Asker_TellerClaimsProof.lean", "«what_is_asked_is_answered» := what_is_asked_is_answered (Keg_A := Keg_A) (Keg_B := Keg_B) }",
            "«what_is_asked_is_answered» := what_is_asked_is_answered (Keg_A := Keg_A) (Keg_B := Keg_B), "
            "«a_teller_made_is_full» := by have full := Keg.Laws.new_is_full (S := Keg_B); simp_all [Network.After, Network.Holds, Teller.new, Teller.level, Bay.new, Bay.level] }")(work)


RED += [("REQ19/DOM-5: as it is, the exchange of Asker and Teller, each over a keg's state, through the codec Slip: proved of every run, where of Keg only its laws are", "Keg Bay Slip Asker Teller Asker_Teller",
         lambda work: None, 0,
         "ALONE Asker_Teller: its Lean, audit and kernel ran where only these were: the domain Stock (Bay Slip Asker Teller Asker_Teller), in full; the laws alone of Keg; and the prover's library"),
        ("REQ19/DOM-5: the proof of the exchange imports Keg's model: no such file, where the exchange is proved", "Keg Bay Slip Asker Teller Asker_Teller",
         replace("proofs/Asker_TellerClaimsProof.lean", "import NetworkFacts\n", "import NetworkFacts\nimport KegModel\n"), 1,
         "unknown module prefix 'KegModel'"),
        ("REQ19/DOM-5: a claim of the exchange that needs a fact Kegs's laws do not state (a keg made is full: true run small): not proved", "Keg Bay Slip Asker Teller Asker_Teller",
         new_teller_full, 1,
         "FAIL: Asker_Teller: a HOLDS of claims/Asker_Teller.claims.cpp is not proved (proofs/Asker_TellerClaimsProof.lean)"),
        ("REQ19/DOM-5: the generator names an end's state by its name alone: the exchange does not compile", "Keg Bay Slip Asker Teller Asker_Teller",
         end_bare, 1,
         "Asker_TellerExchange.lean"),
        ("REQ19/DOM-5: the generator names a wire end's state by its name alone: the exchange does not compile", "Keg Bay Slip Asker Teller Asker_Teller",
         wire_bare, 1,
         "Asker_TellerExchange.lean"),
        ("REQ19/DOM-5: an end over a keg's state answers with a number its one-byte head cannot hold: that it reads datagrams through the codec is not proved", "Keg Bay Slip Asker Teller Asker_Teller",
         head_lost, 1,
         "(258#64).toNat < 256"),
        ("REQ19/DOM-5: a claim that the two ends, each made, hold the same (true run small; was PROVED, with one state of a keg over both): "
         "each end has a keg's state of its own, and it is not proved", "Keg Bay Slip Asker Teller Asker_Teller",
         same_start, 1,
         "⊢ v.snd = u.snd"),
        ("REQ19/DOM-5: the same two ends over Strong::Frames (`frames`; not yet): refused where the exchange is read, saying so", "Keg Bay Slip Asker Teller Asker_Teller",
         with_env(lambda work: open(os.path.join(work, "from", "Asker_Teller"), "w").write("frames\n"), READ_ONLY="claims"), 1,
         "exchange: refused: Asker, an end over Strong::Frames, sees Keg through its laws"),
        ("an exchange's from/ file saying `frames `, a space after it (was a Python traceback: read as a class): refused, saying why", "Keg Bay Slip Asker Teller Asker_Teller",
         with_env(lambda work: open(os.path.join(work, "from", "Asker_Teller"), "w").write("frames \n"), READ_ONLY="claims"), 1,
         "FAIL: Asker_Teller: from/Asker_Teller says other than `frames`: that one word on one line"),
        ]


# A constant of another domain's header (REQ19/DOM-5; docs/QUEUE.md item 160): Round::Tab is written with Jugs's PINT
# (`needs lent/jug.h PINT`) and uses nothing else of Jugs. Its claims file may include that header, since a `needs`
# line of a member of its set names it, and of it names that constant alone, read as its value. Tab is proved with
# Jug not in the run: the header is no file of the set there, which is where the include was refused until 2026-12-31.
RED += [("REQ19/DOM-5: as it is, Tab's claims include jug.h, which Tab's `needs` line names, and name its PINT: proved, Jug not in the run", "Tab",
         lambda work: None, 0,
         "PROVED Tab, as claims/Tab.claims.cpp says it: 1 HOLDS in 1 claims"),
        ("REQ19/DOM-5: Tab's claims name another constant of the needed header, which no `needs` line names: refused, saying so", "Tab",
         with_env(replace("claims/Tab.claims.cpp", "5000 + Jugs::PINT", "5000 + Jugs::PINT + Jugs::SPILL"), READ_ONLY="claims"), 1,
         "Tab.claims.cpp:15: `SPILL`, of jug.h, a header this file includes only because a `needs` line names it, for PINT"),
        ("REQ19/DOM-5: Tab's claims make a jug, a class of the needed header: refused, saying so", "Tab",
         with_env(replace("claims/Tab.claims.cpp", "    HOLDS( t.owed()", "    Jugs::Jug j;\n    HOLDS( t.owed()"), READ_ONLY="claims"), 1,
         "Tab.claims.cpp:15: `Jug`, of jug.h, a header this file includes only because a `needs` line names it, for PINT"),
        ("REQ19/DOM-5: Tab's claims include a header no `needs` line of its set names (keg.h): refused", "Tab",
         with_env(replace("claims/Tab.claims.cpp", '#include "lent/tab.h"\n', '#include "lent/tab.h"\n#include "lent/keg.h"\n'), READ_ONLY="claims"), 1,
         "not a file of the set nor of the prover's own, nor one a `needs` line of a member of the set names"),
        ]


# A constant is read only from its own definition's initializer (the review of a81a8a1, 2026-12-31, T3b and T3c;
# clang_edge.sole_initializer): the declaration read is the definition, the one declaration of the name in what is
# compiled, and its literal is the value Clang gives it in its declared type.
def const_by_type(work):
    """jug.h declares PINT with a literal in its TYPE, and a file it includes defines it 0."""
    open(os.path.join(work, "sample", "lent", "jugdef.h"), "w").write(
        "#pragma once\n#include <cstdint>\n\nnamespace Jugs {\n\nextern const uint32_t PINT = 0;\n\n}\n")
    replace("sample/lent/jug.h", "namespace Jugs {\n", '#include "lent/jugdef.h"\n\nnamespace Jugs {\n')(work)
    replace("sample/lent/jug.h", "static const uint32_t PINT = 568;", "extern const decltype( 568u ) PINT;")(work)


RED += [("a needed constant declared with a literal in its type, `extern const decltype( 568u ) PINT;`, and defined 0 by an included file: "
         "not read as 568 (was PROVED of `owed() <= 4500 + PINT`, false of the C++): refused", "Tab",
         with_env(const_by_type, READ_ONLY="1"), 2,
         "the constant `PINT` is not read: what declares it is not its definition"),
        ("a needed constant whose literal is not its value in its declared type (`static const uint8_t PINT = 568;`): refused, saying both", "Tab",
         with_env(replace("sample/lent/jug.h", "static const uint32_t PINT = 568;", "static const uint8_t PINT = 568;"), READ_ONLY="1"), 2,
         "is made of the literal 568, and is 56 in its declared type"),
        # the second review, 2026-12-31 (K3, K1, K4, T5): a constant INSIDE a class is held to the same
        ("a constant in a class whose literal is not its value in its type (`static const bool ON = 2;`, 1 in the C++; was read as 2, and PROVED): refused, saying both", "Keg",
         with_env(lambda work: (replace("sample/lent/keg.h", "  void draw( uint32_t n ) pre( n <= level() ) { ml = ml - n; }",
                                        "  static const bool ON = 2;\n  void draw( uint32_t n ) pre( n <= level() ) { ml = ml - n; if ( ml == 1337 ) ml = ml + 665 - ON; }")(work)), READ_ONLY="1"), 2,
         "the constant `ON` is made of the literal 2, and is 1 in its declared type"),
        ("a constant in a class declared with a literal in its TYPE and no value (`static const decltype( 1337u ) TOP;`, defined elsewhere; was read as 1337): refused", "Keg",
         with_env(lambda work: (replace("sample/lent/keg.h", "  void draw( uint32_t n ) pre( n <= level() ) { ml = ml - n; }",
                                        "  static const decltype( 1337u ) TOP;\n  void draw( uint32_t n ) pre( n <= level() ) { ml = ml - n; if ( ml == 1337 ) ml = TOP; }")(work)), READ_ONLY="1"), 2,
         "the constant `TOP` is not read: its definition gives it no value"),
        ("a constant in a class, used from a class of another domain (`Kegs::Keg::ON`, a bool made of 2): refused where the class is read", "Keg Bay",
         with_env(lambda work: (replace("sample/lent/keg.h", "  void draw( uint32_t n ) pre( n <= level() ) { ml = ml - n; }",
                                        "  static const bool ON = 2;\n  void draw( uint32_t n ) pre( n <= level() ) { ml = ml - n; }")(work),
                                replace("sample/lent/bay.h", "taken = taken + 1;", "taken = taken + Kegs::Keg::ON;")(work)), READ_ONLY="1"), 2,
         "the constant `ON` is made of the literal 2, and is 1 in its declared type"),
        ]


# A domain's public constants are of its ABI (the owner, 2027-01-01: "that is a statement of namespace -- not ::imp is
# abi"): a class that says `uses Jug` has Jugs's PINT, in its code and in its claims file, with no `needs` line
# (Round::Slate); and what is under another domain's ::imp is its inside, named by nothing outside it.
DREGS = replace("sample/lent/jug.h", "static const uint32_t SPILL = 3;",
                "static const uint32_t SPILL = 3;\n\nnamespace imp { static const uint32_t DREGS = 7; inline uint32_t lees() { return 7; } struct Lees { uint32_t n; }; }")
RED += [("REQ19/DOM-5: as it is, Slate, which uses Jug and is written with Jugs's PINT, of Jug's ABI: proved, its claim of it too", "Jug Slate",
         lambda work: None, 0,
         "PROVED Slate, as claims/Slate.claims.cpp says it: 1 HOLDS in 1 claims"),
        ("REQ19/DOM-5: a claim of Slate names a constant of Jugs that Jug's from/ file does not name, so not in its ABI as written (SPILL; QUEUE 163): refused", "Jug Slate",
         with_env(replace("claims/Slate.claims.cpp", "3000 + Jugs::PINT", "3000 + Jugs::SPILL"), READ_ONLY="claims"), 1,
         "`SPILL`, a number not declared in the claim where it is read"),
        ("REQ19/DOM-5: Slate does not say `uses Jug`: it has nothing of Jugs, its constants neither", "Jug Slate",
         with_env(replace("from/Slate", "uses Jug\n", ""), READ_ONLY="claims"), 2,
         "use of undeclared identifier 'Jugs'"),
        ("the inside of a domain: a `needs` line names a constant under another domain's ::imp (was read): refused, saying so", "Jug Tab",
         with_env(both(DREGS, both(replace_each("sample/lent/tab.h", "Jugs::PINT", "Jugs::imp::DREGS"),
                                   replace("from/Tab", "needs lent/jug.h PINT", "needs lent/jug.h DREGS"))), READ_ONLY="1"), 2,
         "a `needs` line names `DREGS`, which is under Jugs::imp: the inside of Jugs"),
        ("the inside of a domain: a user's code names a constant under the ::imp of a domain it uses: refused, saying so", "Jug Slate",
         with_env(both(DREGS, replace_each("sample/lent/slate.h", "Jugs::PINT", "Jugs::imp::DREGS")), READ_ONLY="1"), 2,
         "the inside of Jugs is no part of the text a user of it is read with"),
        ("the inside of a domain: a claims file names a constant under the ::imp of a domain its class uses: refused, saying so", "Jug Slate",
         with_env(both(DREGS, replace("claims/Slate.claims.cpp", "3000 + Jugs::PINT", "3000 + Jugs::imp::DREGS")), READ_ONLY="claims"), 1,
         "`DREGS`, which is under Jugs::imp: the inside of Jugs, which a claim does not name"),
        ("the inside of a domain: a claims file calls a function under the ::imp of a domain its class uses: refused, saying so", "Jug Slate",
         with_env(both(DREGS, replace("claims/Slate.claims.cpp", "3000 + Jugs::PINT", "3000 + Jugs::PINT + 0 * Jugs::imp::lees()")), READ_ONLY="claims"), 1,
         "`lees`, which is under Jugs::imp: the inside of Jugs, which a claim does not name"),
        ("the inside of a domain: a claims file makes a value of a class under the ::imp of a domain its class uses: refused, saying so", "Jug Slate",
         with_env(both(DREGS, replace("claims/Slate.claims.cpp", "HOLDS( s.owed()", "Jugs::imp::Lees l; HOLDS( s.owed()")), READ_ONLY="claims"), 1,
         "`Lees`, which is under Jugs::imp: the inside of Jugs, which a claim does not name"),
        ("the inside of a domain: a user's code calls a function under the ::imp of a domain it uses (spare's Stock::imp::spare): refused, saying so", "Keg Rack imp_spare spare Depot",
         with_env(both(replace("sample/lent/depot.h", "rack.refill();", "rack.refill(); (void) Stock::imp::spare();"),
                       replace("sample/lent/depot.h", '#include "lent/rack.h"', '#include "lent/rack.h"\n#include "lent/spare.h"'),
                       lambda work: open(os.path.join(work, "from", "Depot"), "a").write("uses spare\n")), READ_ONLY="1"), 2,
         "the inside of a domain (what is under its imp) is no part of the text a user of it is read with"),
        ("the inside of a domain: a class of another domain says `uses` of a function under Stock::imp: refused, saying so", "Keg Rack imp_spare Depot",
         with_env(lambda work: open(os.path.join(work, "from", "Depot"), "a").write("uses imp_spare\n"), READ_ONLY="1"), 1,
         "FAIL: Depot: it uses imp_spare (Stock::imp::spare), which is under Stock::imp: the inside of Stock"),
        ]


def constants_in_abi():
    """A public constant's value is of its domain's ABI, and a change of it is a change for its users: Jug's ABI
    (gen/Jug.abi) lists PINT with its value, and with another value the ABI and the model of a class that uses Jug
    (Slate) are other texts, so every check keyed by them is made again. No Lean."""
    def read(edit):
        with tempfile.TemporaryDirectory() as d:
            work = os.path.join(d, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            edit(work)
            r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Jug", "Slate"], capture_output=True, text=True,
                               env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="claims"))
            tree = json.load(open(os.path.join(work, "gen", "Jug.tree")))["klass"].get("public_constants") if r.returncode == 0 else None
            return r.returncode, tree, open(os.path.join(work, "gen", "SlateModel.lean")).read() if r.returncode == 0 else ""
    code, tree, model = read(lambda work: None)
    abi = open(os.path.join(HERE, "gen", "Jug.abi")).read()
    check("constants: Jug's ABI lists Jugs's PINT with its value, its tree says it, and Slate's model is of it",
          code == 0 and "const Jugs::PINT = 568\n" in abi and tree == {"~": "dict", "items": [["Jugs::PINT", 568]]} and "568#32" in model,
          "(exit %d) %s" % (code, tree))
    code, tree2, model2 = read(replace("sample/lent/jug.h", "static const uint32_t PINT = 568;", "static const uint32_t PINT = 569;"))
    check("constants: PINT made 569: Jug's tree says 569, and Slate's model is another text (its checks are made again)",
          code == 0 and tree2 == {"~": "dict", "items": [["Jugs::PINT", 569]]} and model2 != model and "569#32" in model2, "(exit %d) %s" % (code, tree2))


# A part's states in the part's own order (the review of a81a8a1, 2026-12-31, O1): Stock::Vault has a Stock::Cellar, which
# has a keg and a water tank, of two other domains; from/Vault says `uses Water` before `uses Keg`, from/Cellar the other way.
def part_order_dropped(work):
    """The generator made to apply a part's states in the container's order."""
    replace("cxxtypes.py", '            parts[u] = [x for x in orders.get(u, []) if x in states] + [x for x in states if x not in orders.get(u, [])]',
            '            parts[u] = states')(work)


RED += [("REQ19/DOM-5: as it is, Vault, with a cellar over a keg's state and a water tank's, which Vault's file says in the other order: proved", "Keg Water Cellar Vault",
         lambda work: None, 0,
         "ALONE Vault: its Lean, audit and kernel ran where only these were: the domain Stock (Cellar Vault), in full; the laws alone of Water Keg; and the prover's library"),
        ("REQ19/DOM-5: the generator applies the cellar's states in the vault's order, `(Cellar Water_S Keg_S)`: the vault's model does not compile", "Keg Water Cellar Vault",
         part_order_dropped, 1,
         "Cellar Water_S Keg_S"),
        ]


# A member seen by its model that sees another domain only as a local (REQ19/DOM-5; docs/QUEUE.md item 159): Stock::imp::spare
# makes a keg, so each definition of its model is given a state of a keg, and no state of its own is over one. Stock::spare
# calls it: its model hands that state on by name (prove.sh says what a use seen by its model sees, Klass.given).
def given_dropped(work):
    """The generator made to hand a member seen by its model only the states its own state is over."""
    replace("cxxtypes.py", '    states = list(dict.fromkeys(states + list(NAMING["given"].get(name, []))))\n', '')(work)


RED += [("REQ19/DOM-5: as it is, spare, which calls imp_spare of its own domain, which makes a keg of another: proved where of Keg only its laws are", "Keg imp_spare spare",
         lambda work: None, 0,
         "ALONE spare: its Lean, audit and kernel ran where only these were: the domain Stock (imp_spare spare), in full; the laws alone of Keg; and the prover's library"),
        ("REQ19/DOM-5: spare calls imp_spare, which sees Keg through its laws, and does not say `uses Keg`: refused where it is read (its text names Kegs)", "Keg imp_spare spare",
         with_env(replace("from/spare", "uses Keg\n", ""), READ_ONLY="1"), 2,
         "use of undeclared identifier 'Kegs'"),
        ("REQ19/DOM-5: the generator hands imp_spare no state of a keg where spare calls it: spare's model does not compile", "Keg imp_spare spare",
         given_dropped, 1,
         "Keg.ABI"),
        ]


# A class of another domain with, as a part, a class with laws whose own model is over a state (REQ19/DOM-5; docs/QUEUE.md
# item 159): Yard::Depot has a Stock::Rack, which has a keg. Depot's state is over a rack's state alone; where the real
# thing runs, the comparison, a rack is its model over a keg's, `(Depot (Rack Keg))`.
def laws_part_bare(work):
    """The generator made to name a part seen through its laws, in the comparison, by its model with no state."""
    replace("cxxtypes.py", "        if u != k.name and not uk.generic and states_of(uk, seen):",
            "        if u != k.name and u not in seen and not uk.generic and states_of(uk, seen):")(work)


RED += [("REQ19/DOM-5: as it is, Depot, of the domain Yard, with a rack of Stock's that has a keg: proved where of Rack and Keg only their laws are, and compared", "Keg Rack Depot",
         lambda work: None, 0,
         "ALONE Depot: its Lean, audit and kernel ran where only these were: the domain Yard (Depot), in full; the laws alone of Keg Rack; and the prover's library"),
        ("REQ19/DOM-5: Depot's proof imports the model of the rack it has (RackModel): not there, where Depot is proved", "Keg Rack Depot",
         replace("proofs/DepotProof.lean", "import DepotOwed\n", "import DepotOwed\nimport RackModel\n"), 1,
         "unknown module prefix 'RackModel'"),
        ("REQ19/DOM-5: Depot's proof takes a fact of a rack that Stock's laws do not state (a rack made is full): no such law", "Keg Rack Depot",
         replace("proofs/DepotProof.lean", "  simp [Depot.level, hv]\n", "  have := laws_Rack.new_is_full\n  simp [Depot.level, hv]\n"), 1,
         "FAIL: Depot: a proof does not hold"),
        ("REQ19/DOM-5: the generator names the rack, in the comparison, by its model with no state: the comparison does not compile", "Keg Rack Depot",
         laws_part_bare, 1,
         "Rack"),
        ]


# What the reviews did not try, tried (2026-12-31): one name lent twice where proved code calls; a method of a class,
# not a function, lent a `U&`.
def wrote(rel, text):
    def edit(work):
        open(os.path.join(work, rel), "w").write(text)
    return edit


def lent_twice(work):
    """Mix::two, lent two kegs to change, and Shift::twice, which hands it one keg as both. (gen/ as committed
    beside them: a reading alone writes no laws, and Keg's are what its users are read through.)"""
    shutil.copytree(os.path.join(HERE, "gen"), os.path.join(work, "gen"))
    wrote("sample/lent/two.h", '#pragma once\n#include <cstdint>\n\n#include "lent/keg.h"\n\nnamespace Mix {\n\ninline void two( Kegs::Keg& a, Kegs::Keg& b ) noexcept\n'
          '{\n  a.fill();\n  if ( b.level() >= 250 ) b.draw( 250 );\n}\n\n}\n')(work)
    wrote("from/two", "lent/two.h function Mix::two\nuses Keg\nlaws\n")(work)
    wrote("sample/lent/twice.h", '#pragma once\n#include <cstdint>\n\n#include "lent/keg.h"\n#include "lent/two.h"\n\nnamespace Shift {\n\ninline void twice( Kegs::Keg& keg ) noexcept\n'
          '{\n  Mix::two( keg, keg );\n}\n\n}\n')(work)
    wrote("from/twice", "lent/twice.h function Shift::twice\nuses Keg\nuses two\n")(work)


def method_lent(work):
    """Bars::Bar, a class one of whose methods is lent a keg to change. (gen/ as committed, as lent_twice.)"""
    shutil.copytree(os.path.join(HERE, "gen"), os.path.join(work, "gen"))
    wrote("sample/lent/bar.h", '#pragma once\n#include <cstdint>\n\n#include "lent/keg.h"\n\nnamespace Bars {\n\nclass Bar {\npublic:\n  Bar() noexcept : served( 0 ) {}\n\n'
          '  void serve( Kegs::Keg& keg ) noexcept { keg.fill(); if ( served < 1000 ) served = served + 1; }\n\n'
          '  bool invariant() const { return served <= 1000; }\n\nprivate:\n  uint32_t served;\n};\n\n}\n')(work)
    wrote("from/Bar", "lent/bar.h class Bars::Bar\nuses Keg\nlaws\n")(work)


RED += [
        ("REQ19/DOM-5: proved code hands one keg twice to a function lent two to change: refused where it is read", "Keg two twice",
         with_env(lent_twice, READ_ONLY="1"), 2,
         "a call of 'two' handed one name twice, once lent for writing: the two would be one memory in the C++, and two in the model"),
        ("REQ19/DOM-5: a method of a class, not a function, lent a keg to change: read as a function is (no sample proves one yet)", "Keg Bar",
         with_env(method_lent, READ_ONLY="1"), 0,
         "READ Bar"),
        ]


# A file means wherever it is included what it means alone (subject.same_wherever_included; the third review of
# 2026-12-31, P_macro_plain and M_macro_user; a hole as old as `uses`): a user's file that defines a macro before it
# includes a used domain's header compiles another text of that domain than the one proved.
def macro_before(rel, include, define, name):
    def edit(work):
        shutil.copytree(os.path.join(HERE, "gen"), os.path.join(work, "gen"))
        replace(rel, include, "#define " + define + "\n" + include + "#undef " + name + "\n")(work)
    return edit


# (MACRO_RED: these are of the prover's own text, which reaches every domain, and run no Lean: the narrow check runs
# them whatever NAME it is given, not only where Keg, pull or pair was touched)
MACRO_RED = [("the third review's P_macro_plain: pair.h defines draw( n ) before it includes pull.h, so the pull it compiles is not the pull proved: refused", "Keg pull pair",
         with_env(macro_before("sample/lent/pair.h", '#include "lent/pull.h"\n', "draw( n ) draw( ( n ) * ( keg.level() == 2000 ) )", "draw"), READ_ONLY="1"), 2,
         "pull.h:17: the macro draw is expanded here and defined in pair.h:10, which this file does not include"),
        ("the third review's M_macro_user, of a plain lent domain: serves.h defines level() before it includes holds.h: refused", "Keg holds serves",
         with_env(macro_before("sample/lent/serves.h", '#include "lent/holds.h"\n', "level() level() * 3", "level"), READ_ONLY="1"), 2,
         "holds.h:16: the macro level is expanded here and defined in serves.h:10, which this file does not include"),
        ("the same with an ordinary `uses` (a hole as old as it): pour.h defines return before it includes jar.h, so the Jar it compiles answers 0: refused", "fits Jar pour",
         with_env(macro_before("sample/borrow/pour.h", '#include "set/jar.h"\n', "return return 0 *", "return"), READ_ONLY="1"), 2,
         "the macro return is expanded here and defined in pour.h:14, which this file does not include"),
        ]


# A file ends only a macro of its own (clang_edge.compiler_chosen, since 2026-12-31; the gap same_wherever_included
# left): an #undef, before an #include, of a macro the included file's own includes define.
def undef_before(rel, include, name, define=None, first=""):
    def edit(work):
        shutil.copytree(os.path.join(HERE, "gen"), os.path.join(work, "gen"))
        replace(rel, include, first + "#undef " + name + "\n" + include)(work)
        if define:
            replace(*define)(work)
    return edit


MACRO_RED += [("an #undef, before an #include, of a macro the included file's own includes define: pair.h ends pre, which keg.h defines, before it includes pull.h: refused", "Keg pull pair",
         with_env(undef_before("sample/lent/pair.h", '#include "lent/pull.h"\n', "pre"), READ_ONLY="1"), 2,
         "pair.h:10: #undef pre, a macro this file does not itself #define before it"),
        ("the same of a macro that is not the contracts' shim: keg.h defines SPARE, and pair.h ends it before it includes pull.h: refused", "Keg pull pair",
         with_env(undef_before("sample/lent/pair.h", '#include "lent/pull.h"\n', "SPARE", ("sample/lent/keg.h", "#ifndef pre\n", "#define SPARE 1\n#ifndef pre\n")), READ_ONLY="1"), 2,
         "pair.h:10: #undef SPARE, a macro this file does not itself #define before it"),
        # (the review of a81a8a1, U2 and U1: the letter kept, a #define of its own first, and another file's macro ended all the same)
        ("an #undef of a macro the file defines itself, the same as another file's: keg.h and pair.h each say `#define SPARE 1`, and pair.h ends it before it includes pull.h: refused", "Keg pull pair",
         with_env(undef_before("sample/lent/pair.h", '#include "lent/pull.h"\n', "SPARE", ("sample/lent/keg.h", "#ifndef pre\n", "#define SPARE 1\n#ifndef pre\n"), "#define SPARE 1\n"), READ_ONLY="1"), 2,
         "pair.h:11: #undef SPARE, a macro another file read here #defines too (keg.h)"),
        ("the same of the contracts' shim, outside its conditional: pair.h says `#ifndef pre`, `#define pre( condition )`, `#endif`, then `#undef pre`, before it includes pull.h: refused", "Keg pull pair",
         with_env(undef_before("sample/lent/pair.h", '#include "lent/pull.h"\n', "pre", None, "#ifndef pre\n#define pre( condition )\n#endif\n"), READ_ONLY="1"), 2,
         "pair.h:13: #undef pre, a macro another file read here #defines too (keg.h)"),
        ]
RED += MACRO_RED



RED += [("the domain alone: as it is, Jar's claim of fits proved where only the domain Jars is", "fits Jar",
         lambda work: None, 0,
         "ALONE Jar: its Lean, audit and kernel ran where only these were: the domain Jars (fits Jar), in full; and the prover's library"),
        ("the domain alone: as it is, pour, outside the domain Jars, proved where of Jar only its laws are", "fits Jar pour",
         lambda work: None, 0,
         "ALONE pour: its Lean, audit and kernel ran where only these were: the domain pour (pour), in full; the laws alone of Jar; and the prover's library"),
        ("the domain alone: a proof of Jar's imports the model of Gauge, proved before it in the run and of no domain of Jar's: no such file", "Gauge fits Jar",
         replace("proofs/JarClaimsProof.lean", "import fitsProof\n", "import fitsProof\nimport GaugeModel\n"), 1,
         "unknown module prefix 'GaugeModel'"),
        ("the domain alone: pour's proof imports Jar's model beside its laws, from outside Jar's domain: no such file", "fits Jar pour",
         replace("proofs/pourProof.lean", "import pourOwed\n", "import pourOwed\nimport JarModel\n"), 1,
         "unknown module prefix 'JarModel'"),
        ("the domain alone: Jar states no laws, and pour uses it from outside its domain: refused, nothing of it may be seen", "fits Jar pour",
         replace("from/Jar", "laws\n", ""), 1,
         "it uses Jar, of another domain, which states no laws"),
        ("the domain alone: as it is, an exchange proved in the domain of its ends, a member of it as they are", "Head Sender Receiver Sender_Receiver",
         lambda work: None, 0,
         "ALONE Sender_Receiver: its Lean, audit and kernel ran where only these were: the domain Post (Head Sender Receiver Sender_Receiver), in full; and the prover's library"),
        ("the domain alone: MinMax named with its namespace (class Strong::MinMax): what it says it THROWS is read as when named without", "MinMax",
         hello_laws(replace("from/MinMax", "src/strong/minmax.h\n", "src/strong/minmax.h class Strong::MinMax\n")), 0,
         "ALONE MinMax: its Lean, audit and kernel ran where only these were: the domain Strong (MinMax), in full; and the prover's library"),
        ("the domain alone: as it is, spread's claims name max, of another domain: owed over max's laws, proved where max's model is not", "max MinMax spread",
         hello_laws(), 0,
         "ALONE spread: its Lean, audit and kernel ran where only these were: the domain spread (spread), in full; the laws alone of MinMax max; and the prover's library"),
        ("the domain alone: spread's claims name max, which states no laws: refused, a claim reasons of another domain through its laws alone", "max MinMax spread",
         hello_laws(replace("from/max", "laws\n", "")), 1,
         "names max, of another domain, which states no laws"),
        ("the domain alone: the proof of spread's claims imports max's proof beside its laws: no such file", "max MinMax spread",
         hello_laws(replace("proofs/spreadClaimsProof.lean", "import spreadProof\n", "import spreadProof\nimport maxProof\n")), 1,
         "unknown module prefix 'maxProof'"),
        ("the domain alone: a class of another namespace said to be of this one (from/Spy: class Jars::Spy, of a class in Evil::Jars): refused where it is read, a name says every namespace it is in", "fits Jar Spy",
         spy_of_another_namespace, 2,
         "0 definitions of a class Jars::Spy"),
        ("the domain alone: Jar's proof, as Lean reads it, changes a compiled file it is checked against, where it is checked: refused", "fits Jar",
         writes_in_the_stage, 1,
         "FAIL: Jar: the proof changed what it is checked against"),
        ("the domain alone: the same, the store already keeping Jar's verdicts of a run before lean.sh was changed: no hit, refused the same", "fits Jar",
         writes_in_the_stage_after_a_hit, 1,
         "FAIL: Jar: the proof changed what it is checked against"),
        ("the domain alone: an exchange whose ends are of two domains (the receiver in a namespace of its own): refused, its claims name both", "Head Sender Receiver Sender_Receiver",
         lambda work: (replace("sample/exchange/receiver.h", "namespace Post {", "namespace Other {")(work),
                       replace("from/Receiver", "class Post::Receiver", "class Other::Receiver")(work),
                       replace_each("claims/Sender_Receiver.claims.cpp", "Post::Receiver", "Other::Receiver")(work)), 1,
         "Sender and Receiver, and the codec Head, are not of one domain (one namespace)"),
        ("the domain alone: a domain with laws that uses another keeps them over that one's laws: its proof imports the other's model: no such file", "Bounds imp_greater",
         replace("proofs/imp_greaterProof.lean", "import imp_greaterOwed\n", "import imp_greaterOwed\nimport BoundsModel\n"), 1,
         "unknown module prefix 'BoundsModel'")]



def red_case(name, klass, edit, code, expect):
    try:
        got, out = prove(edit, klass)
    except SystemExit as e:     # (a mutation whose text is not found: this case fails, not the run; QUEUE item 71)
        got, out = -1, str(e)
    if code is None:
        print("%-78s (exit %d: %s)" % ("noted: " + name[:70], got, out.strip().splitlines()[-1][:60] if out.strip() else ""))
        return
    if got < 0 or got > 128:      # (ended by a signal, as prove.sh ends when a Lean of its was: never the failure a red case waits for)
        check("%s: %s" % (klass, name), False, "killed: no verdict (exit %d) %s" % (got, out.strip()[-300:]))
        return
    check("%s: %s" % (klass, name), got == code and expect in out, "(exit %d) %s" % (got, out.strip()[-300:]))


def red_cases():
    """Each red case of RED as a case of its own, (name, function), for run_cases."""
    return [("%s: %s" % (c[1], c[0]), lambda c=c: red_case(*c)) for c in RED]


def one_case(case):
    """A case, in the process run_cases forked for it alone, with everything it and what it starts
    write caught in a file: [its output, its failures, its seconds]. A case that raises fails, by name."""
    name, f = case
    start = time.monotonic()
    with tempfile.TemporaryFile("w+") as out:
        os.dup2(out.fileno(), 1)
        os.dup2(out.fileno(), 2)
        sys.stdout = sys.stderr = open(1, "w", closefd=False)
        del failures[:]
        try:
            f()
        except (Exception, SystemExit):
            traceback.print_exc()
            failures.append(name + ": raised")
        sys.stdout.flush()
        out.seek(0)
        return [out.read(), list(failures), time.monotonic() - start]


def traced_case(name, own, d, i, before):
    """The case, in a process of its own under strace (testkeys.py), with a TMPDIR of its own; its
    result, kept with its key if it passed."""
    scratch = os.path.realpath(tempfile.mkdtemp(dir=d, prefix="%d." % i))
    log, said = os.path.join(d, "%d.trace" % i), os.path.join(scratch, "case.json")     # (what it writes is its own: not an input)
    start = time.monotonic()
    r = subprocess.run(testkeys.traced([sys.executable, os.path.abspath(__file__), "--one-case", name, said], log),
                       env=dict(os.environ, TMPDIR=scratch), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    try:
        try:
            result = json.load(open(said))
        except (OSError, ValueError):
            return ["%s: its process ended, exit %d, before it said how the case went\n%s" % (name, r.returncode, r.stdout[-2000:]),
                    [name + ": its process ended"], time.monotonic() - start]
        if not result[1]:
            try:
                testkeys.keep(name, own, testkeys.reads(log, os.getcwd()), os.path.realpath(d), result, before)     # (d: this run's own, the scratch in it)
            except testkeys.NoKey as e:
                result[0] += "%s: not kept, no key (%s)\n" % (name, e)
        return result
    finally:        # (each case's copy and trace gone once its key is written, or it is not: what is written is bounded)
        shutil.rmtree(scratch, ignore_errors=True)
        if os.path.exists(log):
            os.remove(log)


def run_cases(cases):
    """Every case at once, as many at a time as the machine has cores (QUEUE item 80; TEST_JOBS=N to
    say otherwise, 1 for one at a time), each in a process forked for it alone: its globals are a
    copy, so a case that sets one, or changes directory, changes nothing of another's. Each case is
    local besides (its own copy of this directory, or a temporary directory of its own: SE1/T5); what
    the cases share they only read, but for PROVER_CACHE, which prove.sh fills by a rename, the same
    entry whichever case makes it first. Each case's output is printed whole when it ends, then a line
    a case in the order given, so a failure is read under its name. The exit code: 1 if any failed."""
    jobs = int(os.environ.get("TEST_JOBS", "0")) or os.cpu_count()
    results, running, waiting = {}, {}, list(range(len(cases)))
    # Each case's verdict keyed by its text and what it read (testkeys.py, QUEUE item 96): one whose key
    # is as when it last passed here is not run again; PROOF_CACHE=off runs every case.
    keyed = testkeys.on()
    before, memo, own, again = (testkeys.repository_texts() if keyed else {}), {}, {}, set()
    for i, (name, f) in enumerate(cases):
        try:
            own[i] = testkeys.own_key(name, f, globals()) if keyed and not getattr(f, "untraced", False) else None
        except testkeys.NoKey as e:
            own[i] = None
            print("%s: no key (%s): run" % (name, e))
        r = testkeys.kept(name, own[i], memo) if own[i] else None
        if r is not None:
            results[i] = r
            again.add(i)
            waiting.remove(i)
    sys.stdout.flush()
    # (keyed, each case's own TMPDIR is in here, and its trace: the caller's TMPDIR (tools/check.sh sets
    # one), else /var/tmp, on a disk, not a /tmp that is memory, which 16 cases at once filled on make, 2026-12-19)
    with tempfile.TemporaryDirectory(dir=(os.environ.get("TMPDIR") or "/var/tmp") if keyed else None) as d:
        while waiting or running:
            while waiting and len(running) < jobs:
                i = waiting.pop(0)
                path = os.path.join(d, "%d.json" % i)
                pid = os.fork()
                if pid == 0:
                    try:
                        result = traced_case(cases[i][0], own[i], d, i, before) if own[i] else one_case(cases[i])
                        with open(path, "w") as said:
                            json.dump(result, said)
                    finally:
                        os._exit(0)
                running[pid] = (i, path)
            pid, status = os.wait()
            i, path = running.pop(pid)
            try:
                results[i] = json.load(open(path))
            except (OSError, ValueError):      # (killed, or ended before it said: no file, or part of one)
                results[i] = ["%s: its process ended, wait status %d, before it said how the case went\n" % (cases[i][0], status),
                              [cases[i][0] + ": its process ended"], 0.0]
            sys.stdout.write(results[i][0])
            sys.stdout.flush()
    print("\n%d cases, %d at a time, %d as when last run here (testkeys.py: each one's text and every file it read the same):" % (len(cases), jobs, len(again)))
    failed = []
    for i, (name, _) in enumerate(cases):
        out, fails, seconds = results[i]
        failed += fails
        print("%-4s %7.1f s  %s%s" % ("FAIL" if fails else "ok", seconds, name[:100], " (as when last run here)" if i in again else ""))
    print("FAIL: %d" % len(failed) if failed else "PASS")
    return 1 if failed else 0

V5_WEAK = """/* code that is not proved, written by REQUIREMENTS_v5's rule: it calls the ABI by its names */
#include "local/bounds.h"
#include "thrown/pile.h"
#include <stdexcept>

inline uint32_t from_outside( uint32_t a, uint32_t b )
{
  Pile pile;
  pile.add( a );
  try {
    return least_or_throw( b ) + a;
  } catch ( const std::logic_error& ) {
    return 0;
  }
}
"""


def ingress_v5(weak):
    """ingress.py by REQUIREMENTS_v5's rule, on Bounds (whose least and greatest say pre), Pile
    (whose least THROWS) and least_or_throw, with WEAK as code that is not proved beside them."""
    names = "Bounds larger Pile Lowest smaller least_or_throw imp_greater greater".split()
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        shutil.rmtree(os.path.join(work, "sample", "stats"))
        shutil.rmtree(os.path.join(work, "sample", "hello-laws"))     # its spread.h calls a `least` (since 97294e3)
        open(os.path.join(work, "sample", "weak", "v5.h"), "w").write(weak)
        env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"))
        env.pop("STRONG_ABI", None)
        r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + names, capture_output=True, text=True, env=env)
        if r.returncode:
            return r.returncode, r.stdout + r.stderr
        r = subprocess.run([sys.executable, os.path.join(work, "ingress.py")] + names, capture_output=True, text=True, env=env)
        return r.returncode, r.stdout + r.stderr


def ingress_cases():
    got, out = ingress_v5(V5_WEAK)
    check("ingress, v5: code that is not proved calls the ABI by its own names, and a method that THROWS: accepted, each place listed",
          got == 0 and "ingress: ok" in out and "each by the ABI" in out and "v5.h:" in out,
          "(exit %d) %s" % (got, out.strip()[-300:]))
    got, out = ingress_v5(V5_WEAK.replace("  pile.add( a );\n", "  pile.add( a );\n  Bounds bounds;\n  bounds.add( a );\n  a = bounds.greatest();\n"))
    check("ingress, v5: code that is not proved calls a method that says pre (its place is imp, where callers are proved): refused",
          got == 1 and "calls greatest, which in Bounds expects something of its caller" in out and "a `pre` is only in `imp`" in out,
          "(exit %d) %s" % (got, out.strip()[-300:]))
    got, out = ingress(lambda work: None)
    check("ingress: as it is, code that is not proved makes a Level by Level::checked, and fills a Tank with it: accepted",
          got == 0 and "ingress: ok" in out and "outside.h:16: tank.fill( Level::checked( anything ) );" in out,
          "(exit %d) %s" % (got, out.strip()[-300:]))
    got, out = ingress(replace("sample/weak/outside.h", "tank.fill( Level::checked( anything ) );",
                               "tank.fill( Level( anything ) );"))
    check("ingress: code that is not proved makes a bounded number itself, tested by nothing: refused",
          got == 1 and "outside.h:" in out and "makes a Level" in out, "(exit %d) %s" % (got, out.strip()[-300:]))
    # By v5's rule a call is refused by the method's name, on any object (ingress.py reads words: it
    # refuses more, never less); the scope of a proved object's name is read under v4 only.
    got, out = ingress_v5(V5_WEAK + """
struct Other { uint32_t greatest() const { return 0; } };
inline uint32_t other_kind() { Other kept; return kept.greatest(); }
""")
    check("ingress, v5: another class's method of the same name as one that says pre: refused too (words, not meanings)",
          got == 1 and "calls greatest, which in Bounds expects something of its caller" in out, "(exit %d) %s" % (got, out.strip()[-300:]))
    def moved(work):
        shutil.move(os.path.join(work, "sample", "weak", "outside.h"), os.path.join(work, "sample", "strong", "outside.h"))
    got, out = ingress(moved)
    check("ingress: code that is not proved stands among what is: refused",
          got == 1 and "and not one of the proved classes" in out, "(exit %d) %s" % (got, out.strip()[-300:]))


LINT_STRONG = """#include <cstddef>
#include "retain.hpp"
namespace Strong {
class Reader
{
private:
  unsigned char kept[4];
  unsigned n;

public:
  Reader() : kept(), n( 0 ) {}
  bool read_checked( const unsigned char* bytes, size_t count )
  {
    n = 0;
    while ( n < 4 && n < count ) {
      kept[n] = bytes[n];
      n += 1;
    }
    return n == 4;
  }
  bool invariant() const { return n <= 4; }
};
inline bool same_checked( const unsigned char* a, size_t na, const unsigned char* b, size_t nb )
{
  return na == nb && ( na == 0 || a[0] == b[0] );
}
}
"""
LINT_RETAIN = """#pragma once
template <typename T> class retain {
  static inline thread_local retain<T>* s_current = nullptr;
  retain<T>* m_previous; T* m_as;
public:
  retain( T* as, bool use = true ) : m_previous( s_current ), m_as( as ) { if ( use ) s_current = this; }
  ~retain() { if ( s_current == this ) s_current = m_previous; }
  class iterator { retain<T>* m_at; public: iterator( retain<T>* at = nullptr ) : m_at( at ) {} T* operator->() { return m_at->m_as; } };
  static iterator begin() { return iterator( s_current ); }
  template <typename TT> friend TT*& recall();
  template <typename TT> friend bool retained();
};
template <typename T> inline bool retained() { return retain<T>::s_current != nullptr; }
template <typename T> inline T*& recall() { return retain<T>::s_current->m_as; }
"""
LINT_WINDOW = """#include <cstddef>
#include <cstdint>
namespace Strong {
template <typename Iterator> class subarray {
  Iterator first; uint64_t count;
public:
  subarray( Iterator a, uint64_t n ) : first( a ), count( n ) {}
  uint64_t size() const { return count; }
  unsigned char at( uint64_t i ) const { return *( first + i ); }
  Iterator data( void ) const { return first; }
};
template <uint64_t A, typename Iterator> class aligned {
  Iterator first; uint64_t count;
public:
  aligned( Iterator a, uint64_t n ) : first( a ), count( n ) {}
  uint64_t size() const { return count; }
};
}
"""
LINT_WEAK = """#include "strong/reader.h"
#include "strong/subarray.h"
#include "retain.hpp"
struct Ctx { int n; };
int deep( void ) { return recall<Ctx>()->n; }
int middle( void ) { return deep(); }
int top( void ) { Ctx c = { 1 }; retain<Ctx> as( &c ); return middle(); }
typedef Strong::subarray<const unsigned char*> Eight;
bool handed( Eight window );
bool hand( void ) { unsigned char eight[8] = { 0 }; return handed( Eight( eight, 8 ) ); }
#include <signal.h>
#include <cstring>
void both( int& a, int& b ) { a += b; }
bool use( const unsigned char* data, const unsigned char* other, size_t n )
{
  Strong::Reader r;
  int x = 0, y = 0;
  both( x, y );
  signal( SIGPIPE, SIG_IGN );
  return r.read_checked( data, n ) && Strong::same_checked( data, n, other, n );
}
"""


def lint(old=None, new=None, env=None, at="strong"):
    """lint.py on a small program: a proved class and function under strong/ (or the directory `at`,
    still STRONG=strong), and one file that uses them."""
    weak, strong = LINT_WEAK, LINT_STRONG
    if old is not None and LINT_STRONG.count(old) == 1 and LINT_WEAK.count(old) == 0:
        strong = strong.replace(old, new)
    elif old is not None:
        assert weak.count(old) == 1, old
        weak = weak.replace(old, new)
    weak, strong = (t.replace('#include "strong/', '#include "%s/' % at) for t in (weak, strong))
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "p", at))
        os.makedirs(os.path.join(d, "p", "weak"))
        open(os.path.join(d, "p", at, "reader.h"), "w").write(strong)
        open(os.path.join(d, "p", at, "subarray.h"), "w").write(LINT_WINDOW)
        os.makedirs(os.path.join(d, "inc"))
        open(os.path.join(d, "inc", "retain.hpp"), "w").write(LINT_RETAIN)
        open(os.path.join(d, "p", "weak", "use.cc"), "w").write(weak)
        r = subprocess.run([sys.executable, os.path.join(HERE, "lint.py")], capture_output=True, text=True,
                           env=dict(os.environ, SUBJECT=os.path.join(d, "p"), STRONG="strong", INCLUDE=os.path.join(d, "inc"), LINT_CACHE="off", **(env or {})))
        return r.returncode, r.stdout + r.stderr


DOMAIN_FILES = {
    "DOMAINS": "# the two domains of a small program\nruler  ruler | ruler/ruler.h\nuser   user  | user/user.h\n",
    "ruler/ruler.h": "#pragma once\n#include \"ruler/inch.h\"\nint length( int n );\n",
    "ruler/inch.h": "#pragma once\nstruct Inch { int n; };\ninline int inches( int n ) { return n; }\n",
    "ruler/ruler.cc": "#include \"ruler/ruler.h\"\nint length( int n ) { return inches( n ) * 2; }\n",
    "user/user.h": "#pragma once\nint measured( int n );\n",
    "user/user.cc": "#include \"user/user.h\"\n#include \"ruler/ruler.h\"\nint measured( int n ) { return length( n ); }\n",
}


# The same program, ruler laid out: its ABI at the top of ruler/, its inside under ruler/imp/, in Ruler::Imp.
LAID_FILES = {
    "DOMAINS": "# the two domains of a small program, one laid out\nApp::Ruler  ruler\nuser   user  | user/user.h\n",
    "ruler/ruler.h": "#pragma once\nnamespace App::Ruler {\nint length( int n );\n}\n",
    "ruler/imp/inch.h": "#pragma once\nnamespace App::Ruler::Imp {\nstruct Inch { int n; };\ninline int inches( int n ) { return n; }\n}\n",
    "ruler/imp/ruler.cc": "#include \"ruler/ruler.h\"\n#include \"ruler/imp/inch.h\"\nint App::Ruler::length( int n ) { return App::Ruler::Imp::inches( n ) * 2; }\n",
    "user/user.h": "#pragma once\nint measured( int n );\n",
    "user/user.cc": "#include \"user/user.h\"\n#include \"ruler/ruler.h\"\nint measured( int n ) { return App::Ruler::length( n ); }\n",
}


# A program that holds a laid-out domain deeper in one named `| *` (every header its ABI), as code not yet divided may.
NESTED_FILES = {
    "DOMAINS": "App::Ruler  app/ruler\napp  app | *\n",
    "app/app.h": "#pragma once\n#include \"app/parts/part.h\"\nint measured( int n );\n",
    "app/parts/part.h": "#pragma once\ninline int part( int n ) { return n; }\n",
    "app/app.cc": "#include \"app/app.h\"\n#include \"app/ruler/ruler.h\"\nint measured( int n ) { return part( App::Ruler::length( n ) ); }\n",
    "app/ruler/ruler.h": "#pragma once\nnamespace App::Ruler {\nint length( int n );\n}\n",
    "app/ruler/imp/inch.h": "#pragma once\nnamespace App::Ruler::Imp {\ninline int inches( int n ) { return n; }\n}\n",
    "app/ruler/imp/ruler.cc": "#include \"app/ruler/ruler.h\"\n#include \"app/ruler/imp/inch.h\"\nint App::Ruler::length( int n ) { return App::Ruler::Imp::inches( n ) * 2; }\n",
}


def domain_lint(edit=None, sample=None, env=None):
    """lint.py on a small program of two domains, ruler and user, with its map; `edit(files)` changes it first."""
    files = dict(DOMAIN_FILES if sample is None else sample)
    if edit is not None:
        edit(files)
    with tempfile.TemporaryDirectory() as d:
        for rel, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(d, "p", rel)), exist_ok=True)
            open(os.path.join(d, "p", rel), "w").write(text)
        os.makedirs(os.path.join(d, "p", "strong"), exist_ok=True)
        r = subprocess.run([sys.executable, os.path.join(HERE, "lint.py")], capture_output=True, text=True,
                           env=dict(os.environ, SUBJECT=os.path.join(d, "p"), STRONG="strong", LINT_CACHE="off",
                                    **({"DOMAINS": "DOMAINS"} if "DOMAINS" in files else {}), **(env or {})))
        return r.returncode, r.stdout + r.stderr


def domain_cases():
    def case(name, edit, code, expect, sample=None, env=None):
        got, out = domain_lint(edit, sample, env)
        check("a domain: " + name, got == code and all((e[1:] not in out) if e.startswith("!") else (e in out) for e in expect),
              "(exit %d) %s" % (got, out.strip()[-400:]))

    def change(rel, old, new):
        def edit(files):
            assert files[rel].count(old) == 1, (rel, old)
            files[rel] = files[rel].replace(old, new)
        return edit

    def add(rel, text):
        def edit(files):
            files[rel] = text
        return edit
    case("as it is, one domain uses another by its ABI: accepted", None, 0, ["lint: ok", "!of ruler's inside"])
    case("a domain includes another's inside: refused",
         change("user/user.cc", '#include "ruler/ruler.h"', '#include "ruler/ruler.h"\n#include "ruler/inch.h"'), 1,
         ["user/user.cc:3: includes ruler/inch.h, of ruler's inside"])
    case("a domain uses a name of another's inside that its ABI header brings in: refused",
         change("user/user.cc", "return length( n );", "return length( inches( n ) );"), 1,
         ["user/user.cc:3: uses inches, of ruler's inside (ruler/inch.h)"])
    case("an ABI header declares a function that gives back a type of its own inside: refused",
         change("ruler/ruler.h", "int length( int n );", "int length( int n );\nInch inch( int n );"), 1,
         ["ruler/ruler.h:4: inch, of ruler's ABI, names Inch, of its inside (ruler/inch.h)"])
    case("an ABI header's inline function has a local of its inside's type: accepted (a body is not the boundary)",
         change("ruler/ruler.h", "int length( int n );", "int length( int n );\ninline int twice( int n ) { Inch i = { n }; return i.n * 2; }"), 0,
         ["lint: ok", "!names Inch"])
    case("a source of no domain: refused", add("loose/loose.cc", "int loose( void ) { return 0; }\n"), 1,
         ["loose/loose.cc: of no domain"])
    case("the map names an ABI header that is not there: refused",
         change("DOMAINS", "user/user.h\n", "user/user.h user/gone.h\n"), 1, ["user's ABI names user/gone.h, which is not there"])
    case("a crossing the map allows: said, not refused",
         lambda files: (change("user/user.cc", "return length( n );", "return length( inches( n ) );")(files),
                        change("DOMAINS", "user/user.h\n", "user/user.h\nallow user/user.cc ruler   # until ruler says inches\n")(files)), 0,
         ["lint: ok", "1 crossing into another domain's inside", "user/user.cc:3: uses inches, of ruler's inside"])
    case("a crossing the map allows that is no longer made: refused, so the line goes",
         change("DOMAINS", "user/user.h\n", "user/user.h\nallow user/user.cc ruler\n"), 1,
         ["allows user/user.cc to reach ruler's inside, and it no longer does"])
    case("laid out, used by its ABI, its inside in App::Ruler::Imp: accepted", None, 0, ["lint: ok", "!App::Ruler's inside"], LAID_FILES)
    case("laid out: another domain uses a name of App::Ruler::Imp: refused",
         lambda files: (change("user/user.cc", '#include "ruler/ruler.h"', '#include "ruler/ruler.h"\n#include "ruler/imp/inch.h"')(files),
                        change("user/user.cc", "return App::Ruler::length( n );", "return App::Ruler::length( App::Ruler::Imp::inches( n ) );")(files)), 1,
         ["user/user.cc:3: includes ruler/imp/inch.h, of App::Ruler's inside", "user/user.cc:4: uses inches, of App::Ruler's inside"], LAID_FILES)
    case("laid out: a header under imp/ declares outside App::Ruler::Imp: refused",
         change("ruler/imp/inch.h", "\n}\n", "\n}\ninline int feet( int n ) { return n * 12; }\n"), 1,
         ["ruler/imp/inch.h:6: feet is of App::Ruler's inside (imp/), and is declared outside App::Ruler::Imp"], LAID_FILES)
    case("laid out: an ABI header declares into App::Ruler::Imp: refused",
         change("ruler/ruler.h", "int length( int n );", "int length( int n );\nnamespace Imp { struct Yard { int n; }; }"), 1,
         ["ruler/ruler.h:4: Yard is declared into App::Ruler::Imp by an ABI header"], LAID_FILES)
    case("laid out: an ABI header declares outside App::Ruler: refused",
         change("ruler/ruler.h", "\n}\n", "\n}\nint loose( int n );\n"), 1,
         ["ruler/ruler.h:5: loose is of App::Ruler's ABI, and is declared outside App::Ruler"], LAID_FILES)
    case("laid out: another domain declares into App::Ruler::Imp: refused",
         change("user/user.h", "int measured( int n );", "int measured( int n );\nnamespace App::Ruler::Imp { int borrowed( int n ); }"), 1,
         ["user/user.h:3: borrowed is declared into App::Ruler::Imp by a file of user"], LAID_FILES)
    case("laid out: an ABI header declares main, and a function of C's linkage, in no namespace: accepted (the language puts them there)",
         change("ruler/ruler.h", "\n}\n", "\n}\nextern \"C\" int ruler_hook( int n );\nint main( void );\n"), 0,
         ["lint: ok", "!declared outside"], LAID_FILES)
    case("laid out: an ABI header declares outside App::Ruler, and the map allows it: said, not refused",
         lambda files: (change("ruler/ruler.h", "\n}\n", "\n}\nint loose( int n );\n")(files),
                        change("DOMAINS", "App::Ruler  ruler\n", "App::Ruler  ruler\nallow ruler/ruler.h App::Ruler   # as another program declares it\n")(files)), 0,
         ["lint: ok", "1 crossing", "ruler/ruler.h:5: loose is of App::Ruler's ABI, and is declared outside App::Ruler"], LAID_FILES)
    case("laid out: another domain declares into App::Ruler, and the map allows it by naming App::Ruler: said, not refused",
         lambda files: (change("user/user.h", "int measured( int n );", "int measured( int n );\nnamespace App::Ruler { int borrowed( int n ); }")(files),
                        change("DOMAINS", "App::Ruler  ruler\n", "App::Ruler  ruler\nallow user/user.h App::Ruler   # by an older naming\n")(files)), 0,
         ["lint: ok", "1 crossing", "user/user.h:3: borrowed is declared into App::Ruler by a file of user"], LAID_FILES)
    case("a header says `using namespace` outside a function: refused",
         change("user/user.h", "int measured( int n );", "int measured( int n );\nnamespace App::Ruler {}\nusing namespace App::Ruler;"), 1,
         ["user/user.h:4: a header says `using namespace` outside a function"], LAID_FILES)
    case("`| *`: every header of the domain is of its ABI, at any depth: another's use of it accepted",
         lambda files: (change("DOMAINS", "ruler  ruler | ruler/ruler.h\n", "ruler  ruler | *\n")(files),
                        change("user/user.cc", '#include "ruler/ruler.h"', '#include "ruler/ruler.h"\n#include "ruler/inch.h"')(files),
                        change("user/user.cc", "return length( n );", "return length( inches( n ) );")(files)), 0,
         ["lint: ok", "!of ruler's inside"])
    case("`| *` around a domain laid out deeper: its headers at any depth are its ABI, and the deeper one's are not",
         None, 0, ["lint: ok", "!inside"], NESTED_FILES)
    case("`| *` around a domain laid out deeper: a use of the deeper one's inside is refused",
         lambda files: (change("app/app.cc", '#include "app/ruler/ruler.h"', '#include "app/ruler/ruler.h"\n#include "app/ruler/imp/inch.h"')(files),
                        change("app/app.cc", "App::Ruler::length( n )", "App::Ruler::Imp::inches( n )")(files)), 1,
         ["app/app.cc:3: includes app/ruler/imp/inch.h, of App::Ruler's inside", "app/app.cc:4: uses inches, of App::Ruler's inside"], NESTED_FILES)
    case("`| *`: its own header's `using namespace`, and its ABI naming its inside, are not refused (its boundary is not drawn)",
         lambda files: (change("app/parts/part.h", "inline int part", "namespace Bits { struct Bit { int n; }; }\nusing namespace Bits;\ninline int part")(files),
                        add("app/parts/bit.cc", "struct Hidden { int n; };\n")(files),
                        change("app/app.h", "int measured( int n );", "int measured( int n );\nstruct Hidden;\nHidden* hidden( void );")(files)), 0,
         ["lint: ok", "!using namespace", "!names Hidden"], NESTED_FILES)
    case("a domain laid out: the same `using namespace` in its header is refused",
         change("app/ruler/ruler.h", "int length( int n );", "int length( int n );\nnamespace Bits {}\nusing namespace Bits;"), 1,
         ["a header says `using namespace` outside a function"], NESTED_FILES)
    case("RULES=\"a domain\": that rule alone: a thread started beside state all share is not refused",
         add("user/threads.cc", "#include <thread>\nint shared = 0;\nvoid go( void ) { std::thread t( [] { shared++; } ); t.join(); }\n"), 0,
         ["lint: ok", "by the rule a domain alone", "!a thread is started"], None, {"RULES": "a domain"})
    case("without RULES, the same thread is refused (the case above is not the program's doing)",
         add("user/threads.cc", "#include <thread>\nint shared = 0;\nvoid go( void ) { std::thread t( [] { shared++; } ); t.join(); }\n"), 1,
         ["a thread is started"])
    case("RULES=\"a domain\": a domain that includes another's inside is still refused",
         change("user/user.cc", '#include "ruler/ruler.h"', '#include "ruler/ruler.h"\n#include "ruler/inch.h"'), 1,
         ["user/user.cc:3: includes ruler/inch.h, of ruler's inside"], None, {"RULES": "a domain"})
    case("a source that reads only as the build has it, without FLAGS: refused, as not read whole",
         add("user/built.cc", "#ifndef BUILT\n#error not as built\n#endif\nint built( void ) { return 1; }\n"), 1,
         ["user/built.cc: not as built"])
    case("and with FLAGS that say it (-DBUILT): read, and accepted",
         add("user/built.cc", "#ifndef BUILT\n#error not as built\n#endif\nint built( void ) { return 1; }\n"), 0,
         ["lint: ok"], None, {"FLAGS": "-DBUILT"})
    case("RULES=\"a domain,a pointer out,an aligned window\": those three: the same thread is not refused",
         add("user/threads.cc", "#include <thread>\nint shared = 0;\nvoid go( void ) { std::thread t( [] { shared++; } ); t.join(); }\n"), 0,
         ["lint: ok", "by the rules a domain and a pointer out and an aligned window", "!a thread is started"], None,
         {"RULES": "a domain,a pointer out,an aligned window"})
    case("RULES of another rule: it will not start",
         None, 1, ["RULES may say only"], None, {"RULES": "one name"})
    case("without a map, the rule is off: accepted, the inside used and all",
         lambda files: (files.pop("DOMAINS"), change("user/user.cc", "return length( n );", "return length( inches( n ) );")(files)), 0,
         ["lint: ok"])


def contract_cache_cases():
    """The cache keyed by contract (queue item 49, REQ5/SHAPE-4; issue #7, step 3): a user is keyed on
    what it may see of a domain with laws, its ABI and laws (gen/U.abi, gen/ULaws.lean), never that
    domain's code. So a change inside MinMax that keeps its ABI and claims proves MinMax alone again,
    and spread, its user, is as it was; a change to MinMax's claims proves spread again."""
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        hello_laws()(work)
        env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), PROOF_CACHE="on")

        def run():
            r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "max", "MinMax", "spread"], capture_output=True, text=True, env=env)
            return r.returncode, r.stdout + r.stderr
        cached = lambda out, c: ("PROVED %s: as when it was last proved here" % c) in out
        # (since 2026-12-17 each check has its key: spread's proof is as it was, its kernel's verdict reused,
        # and its comparison and run small, which run MinMax's code, are made again)
        kept = lambda out, c: cached(out, c) or ("KERNEL %s: its Lean as when" % c) in out
        got, out = run()
        check("cache by contract: as it is: max, MinMax and spread proved", got == 0, out.strip()[-300:])
        replace("sample/src/strong/minmax.h", "if ( !given || x < lo ) lo = x;", "if ( !given || lo > x ) lo = x;")(work)
        got, out = run()
        check("cache by contract: a change inside MinMax that keeps its ABI and claims: MinMax proved again, spread's proof as it was",
              got == 0 and not kept(out, "MinMax") and "PROVED MinMax:" in out and kept(out, "spread"),
              "(exit %d) %s" % (got, out.strip()[-400:]))
        replace("claims/MinMax.claims.cpp", "HOLDS( !( m.any() ) );", "HOLDS( !( m.any() ) );\n  HOLDS( !( m.any() ) );")(work)
        got, out = run()
        check("cache by contract: a claim of MinMax said twice: its laws change, and spread is proved again",
              not kept(out, "spread") and ("PROVED spread" in out or "FAIL: spread" in out),
              "(exit %d) %s" % (got, out.strip()[-400:]))


def replay_key_cases():
    """The replay keyed by what each check reads (prover/README.md, "What a verdict is keyed by"; the
    owner, 2026-12-17: "if an old proof works, then it does work"): a check is made again when what
    decides its verdict changed, and only then. Tally's reading is trusted, so it imports no Cxx.lean;
    Bits's and Gauge's are checked, and do. And the key's reading of a Lean file's imports is Lean's own
    (`lean --deps`) on every file proved here, so that no import is missed by the key."""
    import replay
    names = ["Tally", "Bits", "Gauge"]
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), PROOF_CACHE="on")

        def run():
            r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + names, capture_output=True, text=True, env=env)
            out = r.stdout + r.stderr
            return r.returncode, out, [c for c in names if ("PROVED %s: as when it was last proved here" % c) in out
                                       or ("KERNEL %s: its Lean as when" % c) in out]
        got, out, kept = run()
        check("replay: as it is: Tally, Bits and Gauge proved", got == 0 and kept == [], out.strip()[-300:])
        if got:
            return
        # the key's imports are Lean's: every Lean file proved here, read by replay.py and by `lean --deps`
        differ, read = [], 0
        for top in ("gen", "gen/Reading", "proofs", "."):
            for f in sorted(os.listdir(os.path.join(work, top))):
                path = os.path.join(work, top, f)
                if not f.endswith(".lean") or f == "Audit.lean":
                    continue
                r = subprocess.run([LEAN, "--deps", path], capture_output=True, text=True, cwd=work, env=dict(env, LEAN_PATH=os.path.join(work, "build")))
                if r.returncode:
                    continue        # (a file of a class not proved here: what it imports is not built)
                built = os.path.join(work, "build") + os.sep
                lean = sorted(set(l[len(built):-len(".olean")].replace(os.sep, ".") for l in r.stdout.split() if l.startswith(built)))
                ours = sorted(set(m for m in replay.imports(open(path, "rb").read(), path) if m.split(".")[0] not in replay.TOOLCHAIN))
                read += 1
                if lean != ours:
                    differ.append("%s: Lean %s, replay.py %s" % (f, lean, ours))
        check("replay: the imports the key follows are those Lean reads, on every Lean file proved here", read > 10 and not differ, "(%d read) %s" % (read, "; ".join(differ[:3])))
        replace("prooc.py", "import argparse\n", "import argparse\n# a comment: what is generated is as it was\n")(work)
        got, out, kept = run()
        check("replay: a change to the prover's Python that leaves what it generates as it was: nothing proved again",
              got == 0 and kept == names, "(exit %d, kept %s) %s" % (got, kept, out.strip()[-300:]))
        replace("proofs/BitsProof.lean", "import BitsOwed\n", "import BitsOwed\n-- a comment: the proof file changed\n")(work)
        got, out, kept = run()
        check("replay: a proof file changed: its class's Lean checked again, the others as they were",
              got == 0 and kept == ["Tally", "Gauge"], "(exit %d, kept %s) %s" % (got, kept, out.strip()[-300:]))
        with open(os.path.join(work, "Cxx.lean"), "a") as f:
            f.write("\n-- a comment: a library file that Bits's and Gauge's readings import\n")
        got, out, kept = run()
        check("replay: a library file changed (Cxx.lean): every class that imports it checked again, and no other",
              got == 0 and kept == ["Tally"], "(exit %d, kept %s) %s" % (got, kept, out.strip()[-300:]))
        replace("model/Gauge.hpp", "if (value > limit) value = limit;", "if (value >= limit) value = limit;")(work)
        got, out, kept = run()
        check("replay: a class's statement changed (Gauge's model): that class checked again, and no other",
              kept == ["Tally", "Bits"] and ("PROVED Gauge:" in out or "FAIL: Gauge" in out), "(exit %d, kept %s) %s" % (got, kept, out.strip()[-300:]))


def store_cases():
    """The store (PROOF_STORE; prover/README.md, "The store"; the owner, 2026-12-29: "what lets coders
    move on instead of sit on their hands?", "proved wrong is also proved"): the verdict of each run of
    Lean, the audit and leanchecker kept under the key of what decides it, for every copy of a domain.
    A second copy, elsewhere, makes no check the first made, and says each as kept; a refusal kept is
    the refusal, its lines and exit code the same; a byte changed in a text under a key misses; what is
    no verdict is not kept; two runs keep one key at once; and an entry that is not what it says is a
    CACHE MISTAKE, never used. Needs Lean."""
    lib = "ProocCore,Prooc,Network,NetworkFacts,Frames,Cxx"
    replay_py = os.path.join(HERE, "replay.py")
    with tempfile.TemporaryDirectory() as d:
        store = os.path.join(d, "store")
        os.mkdir(store)

        def world(name, edit=lambda work: None):
            work = os.path.join(d, name, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            edit(work)

            def run(klass, **more):
                env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), PROOF_STORE=store, PROOF_CACHE="on")
                env.update(more)
                r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + klass.split(), capture_output=True, text=True, env=env)
                return r.returncode, r.stdout, r.stderr.replace(work, "WORK")
            return work, run

        def entries():
            return sorted(os.path.join(store, top, f) for top in os.listdir(store) if len(top) == 2 for f in os.listdir(os.path.join(store, top)))

        def unkept(out):
            return re.sub(r"^KEPT .*\n", "", out, flags=re.M)

        def says_kept(out):
            return re.findall(r"^KEPT (.*?): (accepted|refused) already", out, flags=re.M)

        # a class proved in one copy, then in another, elsewhere
        work_a, run = world("a")
        got_a, out_a, err_a = run("Gauge")
        made = entries()
        check("store: as it is, the store empty: Gauge proved, nothing said kept, each verdict kept",
              got_a == 0 and "PROVED Gauge:" in out_a and not says_kept(out_a) and len(made) >= 10, "(exit %d, %d entries) %s" % (got_a, len(made), out_a.strip()[-300:]))
        if got_a:
            return
        work_b, run = world("b")
        got, out, err = run("Gauge")
        check("store: a second copy, elsewhere: every check the first made said kept, none made, and what is said besides the same",
              got == 0 and len(says_kept(out)) == len(made) and entries() == made and unkept(out) == out_a and err == err_a
              and all(v == "accepted" for _, v in says_kept(out)),
              "(exit %d, %d said kept of %d, %d entries) %s" % (got, len(says_kept(out)), len(made), len(entries()), out.strip()[-300:]))
        check("store: a hit says its check and its key",
              re.search(r"^KEPT proofs/GaugeProof\.lean: accepted already, as the store keeps it \(lean, key [0-9a-f]{64}\)$", out, re.M) is not None
              and re.search(r"^KEPT audit Gauge: accepted already, as the store keeps it \(audit Gauge, key [0-9a-f]{64}\)$", out, re.M) is not None, out[:400])
        # the key: the same in two copies, and another when a byte of a library module changes
        own = ["--own", "GaugeModel=gen/GaugeModel.lean", "--own", "GaugeOwed=gen/GaugeOwed.lean", "--own", "GaugeProof=proofs/GaugeProof.lean"]

        def key(work, home):
            r = subprocess.run([sys.executable, replay_py, "lean", "--home", home, "--lib", lib, "--made", "", "--built"] + own + ["GaugeProof"],
                               capture_output=True, text=True, cwd=work, env=dict(os.environ, LEAN=LEAN))
            return r.stdout.strip() or r.stderr.strip()
        other = os.path.join(d, "home")
        os.mkdir(other)
        # (the prover elsewhere: all of it that a key is of. Since 2dc1431 that is lean.sh and capped.sh too, which this
        # home did not have, so replay.py said "no key: .../home/lean.sh: not there" and these two checks failed, unseen
        # until the gate of 2026-12-31. A real run cannot meet that: its home is prove.sh's own directory, and the
        # lean.sh there is what runs every Lean.)
        for f in os.listdir(work_b):
            if f.endswith(".lean") or f in ("allowlist.py", "lean.sh", "capped.sh"):
                shutil.copy(os.path.join(work_b, f), other)
        same = key(work_a, work_a), key(work_b, work_b), key(work_b, other)
        for f in ("lean.sh", "capped.sh"):      # what runs the check, and what seals it: a byte more, another key; and back
            text = open(os.path.join(other, f)).read()
            open(os.path.join(other, f), "a").write("\n")
            check("store: a byte more in %s, which every check runs through: another key" % f,
                  re.fullmatch(r"[0-9a-f]{64}", key(work_b, other)) is not None and key(work_b, other) != same[0], key(work_b, other))
            open(os.path.join(other, f), "w").write(text)
        with open(os.path.join(other, "ProocCore.lean"), "a") as f:
            f.write(" ")
        check("store: a check's key is the same in two copies of a domain, and with the library elsewhere",
              len(set(same)) == 1 and re.fullmatch(r"[0-9a-f]{64}", same[0]) is not None, str(same))
        check("store: a byte more in a library module that a proof imports (ProocCore.lean): another key",
              re.fullmatch(r"[0-9a-f]{64}", key(work_b, other)) is not None and key(work_b, other) != same[0], key(work_b, other))
        # a byte changed in a proof: its check, and each that reads it, made again; the others kept
        work, run = world("byte", replace("proofs/GaugeProof.lean", "import GaugeOwed\n", "import GaugeOwed\n-- a comment: the proof file changed\n"))
        got, out, err = run("Gauge")
        said = [w for w, _ in says_kept(out)]
        check("store: a byte changed in a proof file: its check, its audit and the kernel asked again are made, the model's is kept",
              got == 0 and "gen/GaugeModel.lean" in said and "gen/GaugeOwed.lean" in said and "gen/Reading/GaugeProof.lean" in said
              and not {"proofs/GaugeProof.lean", "audit Gauge", "leanchecker GaugeProof"} & set(said) and len(entries()) >= len(made) + 3,
              "(exit %d, kept %s) %s" % (got, said, out.strip()[-300:]))
        # a refusal kept is the refusal: Lean's, then the audit's
        fuse = replace("model/Fuse.hpp", "if ( blows == 3 ) {", "if ( blows == 4 ) {")
        _, run = world("f1", fuse)
        got_1, out_1, err_1 = run("Fuse")
        _, run = world("f2", fuse)
        got, out, err = run("Fuse")
        check("store: Lean's refusal of a proof, kept: in a second copy the same lines and exit code, said kept, Lean not run",
              got_1 == 1 and "FAIL: Fuse: a proof does not hold" in out_1 and "FuseProof.lean:" in out_1 and not says_kept(out_1)
              and (got, unkept(out), err) == (got_1, out_1, err_1) and ("proofs/FuseProof.lean", "refused") in says_kept(out) and len(says_kept(out)) == 3,
              "(exit %d then %d, kept %s) %s" % (got_1, got, says_kept(out), out.strip()[-300:]))
        _, run = world("f3", fuse)
        got, out, err = run("Fuse", PROOF_CACHE="off")
        check("store: PROOF_CACHE=off: every check made, nothing of the store read (a release)", (got, out, err) == (got_1, out_1, err_1), out.strip()[-300:])
        # a Lean that is killed gave no verdict, and none is kept: the same text, checked after, is checked
        # (Killed by the Lean it is given, not by an edit of capped.sh as killed_at does: capped.sh is in every key since
        # 2dc1431, so a copy with another capped.sh keeps under other keys, and the same text checked after, with the
        # real one, met none of the two kept: "said kept []", a failure of this case and not of the store, unseen
        # until the gate of 2026-12-31. The Lean's path is in no key; its --version is, and this one's is the real one's.)
        later = replace("model/Fuse.hpp", "if ( blows == 3 ) {", "if ( blows == 5 ) {")
        real = os.path.realpath(shutil.which(LEAN))
        root = os.path.join(d, "lean-killed-on-FuseProof")      # (a toolchain as the real one is laid out: what is beside bin/ is found from the Lean's path)
        os.makedirs(os.path.join(root, "bin"))
        for f in os.listdir(os.path.dirname(os.path.dirname(real))):
            if f != "bin":
                os.symlink(os.path.join(os.path.dirname(os.path.dirname(real)), f), os.path.join(root, f))
        for f in os.listdir(os.path.dirname(real)):
            if f != "lean":
                os.symlink(os.path.join(os.path.dirname(real), f), os.path.join(root, "bin", f))
        killer = os.path.join(root, "bin", "lean")
        with open(killer, "w") as f:
            # (exit 137, what a run ended by KILL is seen as: under the seal this is the first process of its namespace,
            # which no signal of its own ends)
            f.write('#!/bin/sh\ncase "$*" in *proofs/FuseProof.lean*) exit 137 ;; esac\nexec "%s" "$@"\n' % real)
        os.chmod(killer, 0o755)
        _, run = world("k1", later)
        n = len(entries())
        got_k, out_k, err_k = run("Fuse", LEAN=killer)
        kept_k = len(entries()) - n
        _, run = world("k2", later)
        got, out, err = run("Fuse")
        check("store: a Lean killed on a proof: KILLED, nothing kept of it (its model's and what is owed, 2 entries); the same text after is checked, not said kept",
              got_k == 137 and "KILLED: Lean, on proofs/FuseProof.lean" in err_k and kept_k == 2
              and got == 1 and "FAIL: Fuse: a proof does not hold" in out and [w for w, _ in says_kept(out)] == ["gen/FuseModel.lean", "gen/FuseOwed.lean"],
              "(exit %d, %d kept; then exit %d, said kept %s) %s" % (got_k, kept_k, got, says_kept(out), (out_k + err_k).strip()[-300:]))
        owed = replace("proofs/GaugeProof.lean", OWED, "theorem owed : True := trivial\n")
        _, run = world("g1", owed)
        got_1, out_1, err_1 = run("Gauge")
        _, run = world("g2", owed)
        got, out, err = run("Gauge")
        check("store: the audit's refusal of a proof, kept: in a second copy the same lines and exit code, said kept",
              got_1 == 1 and "REFUSED: " in out_1 and "FAIL: Gauge: the audit refused the proof" in out_1
              and (got, unkept(out), err) == (got_1, unkept(out_1), err_1) and ("audit Gauge", "refused") in says_kept(out)
              and ("audit Gauge", "refused") not in says_kept(out_1),
              "(exit %d then %d, kept %s) %s" % (got_1, got, says_kept(out), out.strip()[-300:]))

        # what is no verdict is not kept; what is, is given back as it was
        def cli(mode, *args, files=None):
            return subprocess.run([sys.executable, replay_py, mode] + list(args) + ["--out", files + ".out", "--err", files + ".err"],
                                  capture_output=True, text=True, env=dict(os.environ, PROOF_STORE=store))
        f = os.path.join(d, "said")
        olean = os.path.join(d, "x.olean")
        k = hashlib.sha256(b"a key").hexdigest()
        before = entries()
        open(f + ".err", "w").write("")
        open(olean, "wb").write(b"compiled\n")
        open(f + ".out", "w").write("x.lean:1:2: error: no\n")
        cli("keep", "lean", k, "137", files=f)                      # killed
        cli("keep", "lean", k, "2", files=f)                        # not started
        cli("keep", "leanchecker X", k, "1", files=f)               # (its refusal is never kept: made each time)
        open(f + ".out", "w").write("no room to write\n")
        cli("keep", "lean", k, "1", files=f)                        # 1, and not as Lean says an error
        cli("keep", "audit X", k, "1", files=f)                     # 1, and not REFUSED
        cli("keep", "lean", k, "0", "--olean", os.path.join(d, "none.olean"), files=f)    # accepted, and no compiled file
        check("store: a kill (137), a failure to start (2), a 1 that is not the program's refusal, an acceptance with no compiled file: nothing kept",
              entries() == before and cli("kept", "lean", k, files=f).returncode == 3, str(len(entries()) - len(before)))
        # two runs keep one key at once
        open(f + ".out", "w").write("a warning\n")
        at_once = [subprocess.Popen([sys.executable, replay_py, "keep", "lean", k, "0", "--olean", olean, "--out", f + ".out", "--err", f + ".err"],
                                 env=dict(os.environ, PROOF_STORE=store)) for _ in range(12)]
        codes = [p.wait() for p in at_once]
        g = os.path.join(d, "got")
        r = cli("kept", "lean", k, "--olean", g + ".olean", files=g)
        check("store: twelve runs keep one key at once: one entry, whole, nothing left beside it, and it is given back as it was kept",
              codes == [0] * 12 and len(entries()) == len(before) + 1 and not [e for e in entries() if ".part." in e]
              and (r.returncode, r.stdout.strip()) == (0, "0") and open(g + ".out").read() == "a warning\n" and open(g + ".olean", "rb").read() == b"compiled\n",
              "%s %s %s" % (codes, r.returncode, r.stdout + r.stderr))
        # an entry that is not what it says
        mine = [e for e in entries() if e not in before][0]
        k2 = hashlib.sha256(b"another key").hexdigest()
        cli("keep", "lean", k2, "0", "--olean", olean, files=f)
        other_entry = [e for e in entries() if e not in before and e != mine][0]
        shutil.copy(mine, other_entry)                               # whole, by its hash, and of another check
        r2 = cli("kept", "lean", k2, "--olean", g + ".olean", files=g)
        data = open(mine, "rb").read()
        open(mine, "wb").write(data[:-1] + bytes([data[-1] ^ 1]))    # one bit of the compiled file
        r1 = cli("kept", "lean", k, "--olean", g + ".olean", files=g)
        check("store: an entry with one bit changed, and an entry put under another's name: CACHE MISTAKE, exit 5, never given",
              r1.returncode == 5 and "CACHE MISTAKE" in r1.stderr and r1.stdout == "" and r2.returncode == 5 and "CACHE MISTAKE" in r2.stderr and r2.stdout == "",
              "%d %s / %d %s" % (r1.returncode, r1.stderr, r2.returncode, r2.stderr))
        for e in made:                                               # and of a run: every entry Gauge's checks made, one bit changed
            data = open(e, "rb").read()
            open(e, "wb").write(data[:-1] + bytes([data[-1] ^ 1]))
        _, run = world("m")
        got, out, err = run("Gauge")
        check("store: prove.sh, the entries of Gauge's checks each one bit changed: FAIL: CACHE MISTAKE at the first, nothing proved by it",
              got == 1 and "FAIL: CACHE MISTAKE" in out and "CACHE MISTAKE" in err and "PROVED" not in out and not says_kept(out),
              "(exit %d) %s %s" % (got, out.strip()[-300:], err.strip()[-200:]))
        got, out, err = run("Gauge", PROOF_STORE=os.path.join(d, "no-such"))
        check("store: PROOF_STORE that is not a directory: refused at the start", got == 1 and "is not a directory" in out and "PROVED" not in out, out.strip()[-200:])


def lint_cache_cases():
    """The lint's cache: a file is read as it was before only if nothing it rests on has changed,
    and a copy of the program elsewhere reads what another copy read."""
    def run(root, cache):
        r = subprocess.run([sys.executable, os.path.join(HERE, "lint.py")], capture_output=True, text=True,
                           env=dict(os.environ, SUBJECT=os.path.join(root, "p"), STRONG="strong", DOMAINS="DOMAINS",
                                    LINT_CACHE=cache, LINT_ROOT=root))
        out = r.stdout + r.stderr
        m = re.search(r"lint: cache: (\d+) of (\d+) files", out)
        return r.returncode, out, (int(m.group(1)), int(m.group(2))) if m else None
    def write(root, files):
        for rel, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(root, "p", rel)), exist_ok=True)
            open(os.path.join(root, "p", rel), "w").write(text)
        os.makedirs(os.path.join(root, "p", "strong"), exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        a, b, cache = os.path.join(d, "a"), os.path.join(d, "b"), os.path.join(d, "cache")
        files = dict(DOMAIN_FILES)
        write(a, files)
        first = run(a, cache)
        got, out, hits = run(a, cache)
        check("lint: cached: the same program again: every file as it was read before, and the same said",
              got == 0 and first[0] == 0 and hits and hits[0] == hits[1] > 0
              and [x for x in out.split("\n") if not x.startswith("lint: cache")] == [x for x in first[1].split("\n") if not x.startswith("lint: cache")],
              "(exit %d, %s) %s" % (got, hits, out.strip()[-300:]))
        files["ruler/inch.h"] += "namespace q {}\nusing namespace q;\n"
        write(a, files)
        got, out, hits = run(a, cache)
        check("lint: cached: a header changed since: what includes it is read again, and what it now does is refused",
              got == 1 and "using namespace" in out and hits and hits[0] < hits[1], "(exit %d, %s) %s" % (got, hits, out.strip()[-300:]))
        write(b, files)
        again = run(b, cache)
        check("lint: cached: a copy of the program elsewhere (LINT_ROOT): read as the first copy was, and refused the same",
              again[0] == 1 and again[2] and again[2][0] == again[2][1] and [x for x in again[1].split("\n") if not x.startswith("lint: cache")]
              == [x for x in out.split("\n") if not x.startswith("lint: cache")], "(exit %d, %s) %s" % (again[0], again[2], again[1].strip()[-300:]))


def lint_cases():
    def case(name, old, new, code, expect, env=None, at="strong"):
        got, out = lint(old, new, env, at)
        check("lint: " + name, got == code and all((e[1:] not in out) if e.startswith("!") else (e in out) for e in expect), "(exit %d) %s" % (got, out.strip()[-400:]))
    case("as it is, what is proved is called with arguments that are apart: accepted", None, None, 0,
         ["lint: ok: 3 files", "4 of them of what is under strong/"])
    case("a proved method is handed its own object as the bytes to read: refused",
         "r.read_checked( data, n )", "r.read_checked( reinterpret_cast<const unsigned char*>( &r ), n )", 1,
         ["the object and `bytes` of read_checked are one thing", "the address of a Reader is taken"])
    case("a proved function is handed one thing as two arguments it only reads: accepted (non-const aliases are unique; const ones may not be)",
         "same_checked( data, n, other, n )", "same_checked( data, n, data, n )", 0,
         ["lint: ok", "!are one thing"])
    case("a proved function is handed a part of what its other argument is, both only read: accepted",
         "same_checked( data, n, other, n )", "same_checked( data, n, &data[2], n )", 0,
         ["lint: ok", "!are one thing"])
    case("an argument of what is proved that is not a name, and nothing written: accepted",
         "same_checked( data, n, other, n )", "same_checked( data, n, n ? other : data, n )", 0,
         ["lint: ok", "!not a name"])
    case("an argument of what is proved that is not a name, beside the object it writes: refused (hand a name)",
         "r.read_checked( data, n )", "r.read_checked( n ? other : data, n )", 1,
         ["the object and `bytes` (`n ? other : data`, not a name) of read_checked may be one thing, and one may be written"])
    case("one thing as two arguments of what is not proved, one written: refused too",
         "both( x, y );", "both( x, x );", 1, ["weak/use.cc:", "`a` and `b` of both are one thing", "and one may be written"])
    case("one thing as two arguments of what is not proved, both only read: accepted",
         "void both( int& a, int& b ) { a += b; }",
         "void both( int& a, int& b ) { a += b; }\nint peek( const int& a, const int& b ) { return a + b; }\nint peeked( void ) { int z = 1; return peek( z, z ); }", 0,
         ["lint: ok", "!are one thing"])
    case("one thing as two arguments of what is the system's: said, not refused",
         "both( x, y );", "both( x, y ); sigprocmask( 0, (sigset_t*)data, (sigset_t*)data ); (void)memcmp( data, data, n );", 0,
         ["1 pair of arguments that are one thing, in calls of what is not this program's"])
    case("a thread is started, and nothing that can be written is shared: said", "#include <signal.h>", "#include <signal.h>\n#include <thread>\nvoid work( void ) {}",
         0, ["lint: ok"])
    started = ("int x = 0, y = 0;", "int x = 0, y = 0; std::thread worker( work ); worker.join();")
    def two(name, old2, new2, code, expect):
        global LINT_WEAK
        kept = LINT_WEAK
        LINT_WEAK = LINT_WEAK.replace("#include <signal.h>", "#include <signal.h>\n#include <thread>\nvoid work( void ) {}").replace(*started)
        try:
            case(name, old2, new2, code, expect)
        finally:
            LINT_WEAK = kept
    two("a thread is started with nothing shared: said, each start", None, None, 0, ["1 thread started", "weak/use.cc:"])
    two("a thread is started beside a global that can be written: refused", "void both(", "int counted = 0;\nvoid both(", 1,
        ["a thread is started, and there is state that can be written", "`counted` can be written"][:1])
    case("a global that can be written, and no thread: said", "void both(", "int counted = 0;\nvoid both(", 0,
         ["1 thing that can be written and shared by every object and thread", "`counted`"])
    case("a static in a function that can be written: said", "int x = 0, y = 0;", "int x = 0, y = 0; static int calls = 0; calls += 1;", 0,
         ["`calls` can be written"])
    case("a static member that can be written: said", "void both(", "struct Counts { static int made; };\nint Counts::made = 0;\nvoid both(", 0,
         ["`made` can be written"])
    case("a global that cannot be written, one that is each thread's own, and one made for many threads: none is shared state",
         "void both(", "#include <atomic>\nconst int fixed = 3;\nstatic const char* const name = \"n\";\nconst char words[] = \"w\";\nstatic const int table[2] = { 1, 2 };\nthread_local int mine = 0;\nstd::atomic<int> all( 0 );\nvoid both(", 0, ["lint: ok", "!can be written"])
    case("a static that can be written under strong/: refused", "inline bool same_checked(", "static int seen_before = 0;\ninline bool same_checked(", 1,
         ["reader.h:", "`seen_before` can be written"])
    # STRONG=strong is every directory named strong: a part's own, deeper (a/strong/), as ingress.py reads it.
    case("what is proved stands in a part's own strong/: it is what is proved", None, None, 0,
         ["lint: ok: 3 files", "4 of them of what is under strong/"], at="part/strong")
    case("a static that can be written under a part's strong/: refused", "inline bool same_checked(", "static int seen_before = 0;\ninline bool same_checked(", 1,
         ["part/strong/reader.h:", "`seen_before` can be written"], at="part/strong")
    case("a thread named in a comment is not one", "int x = 0, y = 0;", "int x = 0, y = 0; /* no std::thread here */", 0, ["lint: ok"])
    case("a signal handler that is a function is said", "signal( SIGPIPE, SIG_IGN );", "signal( SIGPIPE, SIG_IGN ); signal( SIGINT, (void (*)(int))0 ); sigaction( SIGINT, 0, 0 );", 0,
         ["1 signal handler", "weak/use.cc:"])
    case("the address of a proved value is taken outside: refused",
         "int x = 0, y = 0;", "int x = 0, y = 0; Strong::Reader* p = &r; (void)p;", 1, ["the address of a Reader is taken"])
    case("a reference to a proved value is cast to something else outside: refused",
         "int x = 0, y = 0;", "int x = 0, y = 0; unsigned& u = reinterpret_cast<unsigned&>( r ); (void)u;", 1,
         ["a Reader is cast to something else"])
    case("a proved value is a member of a union outside: refused",
         "void both(", "union Either { Strong::Reader r; int i; Either() : i( 0 ) {} };\nvoid both(", 1,
         ["a Reader is a member of a union"])
    make = "bool hand( void ) { unsigned char eight[8] = { 0 }; return handed( Eight( eight, 8 ) ); }"
    case("a window's byte is read outside: refused", make,
         "bool hand( void ) { unsigned char eight[8] = { 0 }; Eight w( eight, 8 ); return w.at( 0 ) == 0; }", 1, ["at is called"])
    case("a window is kept in a field: refused", make, make + "\nstruct Keeps { Eight kept; };", 1,
         ["a subarray, a window on an array, is a field"])
    case("a window is a static: refused", make,
         "bool hand( void ) { static unsigned char eight[8]; static Eight kept( eight, 8 ); return handed( kept ); }", 1,
         ["is a global or a static"])
    case("a window is what a function gives back: refused", make,
         make + "\nEight give( void ) { unsigned char gone[8] = { 0 }; return Eight( gone, 8 ); }", 1,
         ["is what a function gives back"])
    case("a window made outside is said, each place", None, None, 0, ["1 window made by code that is not proved", "weak/use.cc:"])
    named = "bool hand( void ) { unsigned char eight[8] = { 0 }; Eight w( eight, 8 ); %s return handed( w ); }"
    pointer = make + "\nint c_reads( const unsigned char* p, uint64_t n );\nint out( Eight w ) { return c_reads( w.data(), 8 ); }"
    case("a window's pointer is taken in a file the program does not name for it: refused (a pointer out)", make, pointer, 1,
         ["a window's pointer is taken (data()) in a file the program does not name for it", "weak/use.cc:"])
    case("a window's pointer is taken in the file the program names for it: accepted, and said", make, pointer, 0,
         ["lint: ok", "1 window pointer taken (data())"], env={"WINDOW_POINTERS": "weak/use.cc"})
    case("a window's pointer is taken in a file, and another file is named for it: refused", make, pointer, 1,
         ["a window's pointer is taken (data())"], env={"WINDOW_POINTERS": "weak/other.cc"})
    aligned = make + "\ntypedef Strong::aligned<16, const unsigned char*> Lined;\nbool lined( Lined w );\n" \
        "bool hand_lined( void ) { alignas( 16 ) unsigned char sixteen[16] = { 0 }; return lined( Lined( sixteen, 16 ) ); }"
    case("an aligned window is made in a file the program does not name for it: refused (an aligned window)", make, aligned, 1,
         ["an aligned window is made in a file the program does not name for it", "weak/use.cc:"])
    case("an aligned window is made in the file the program names for it: accepted, and said", make, aligned, 0,
         ["lint: ok", "1 aligned window made"], env={"ALIGNED_MAKERS": "weak/use.cc"})
    case("a window with a name, and nothing changes what it was made from: accepted", make, named % "", 0, ["lint: ok"])
    case("what a window was made from is assigned to while it is in scope: refused", make, named % "eight[0] = 1;", 1,
         ["a window was made of this at line", "and here it is assigned to"])
    case("what a window was made from is handed to what may write it: refused", make,
         "void fill( unsigned char* into );\n" + named % "fill( eight );", 1, ["it is handed to fill, which may write it"])
    case("what a window was made from has a method that is not const called on it: refused", make,
         "#include <string>\n"
         "bool hand( void ) { std::string g( 8, 'x' ); Eight w( reinterpret_cast<const unsigned char*>( g.data() ), 8 ); g.clear(); return handed( w ); }", 1,
         ["clear, which is not const, is called on it"])
    keeps = "\nclass Keeps { int kept[4]; int one;\npublic:\n  %s\n};"
    case("a method of a class that is not proved gives back a reference to its own state: said", make,
         make + keeps % "const int& first( void ) const { return kept[0]; }", 0,
         ["1 method of a class that is not proved that give back what is of their own object", "first gives back what is of its own object (kept.[0])"])
    case("a method gives back a pointer to its own state: said", make, make + keeps % "int* where( void ) { return &one; }", 0,
         ["where gives back what is of its own object (one)"])
    case("a method gives back its own state by a local, with a number added: said", make,
         make + keeps % "const int* later( void ) const { const int* p = 0; p = kept; return p + 1; }", 0,
         ["later gives back what is of its own object (kept)"])
    case("a method that is not public gives back its own state: it does not leave by that", make,
         make + keeps.replace("public:", "private:") % "int* where( void ) { return &one; }", 0, ["lint: ok"])
    case("a method that gives back its own object is not one that lets state leave", make,
         make + keeps % "Keeps& again( void ) { one += 1; return *this; }", 0, ["lint: ok"])
    case("a method of a class under strong/ gives back a pointer to its own state: refused",
         "  bool invariant() const { return n <= 4; }", "  bool invariant() const { return n <= 4; }\n  const unsigned char* bytes( void ) const { return kept; }", 1,
         ["reader.h:", "bytes gives back what is of its own object (kept)"])
    top = "int top( void ) { Ctx c = { 1 }; retain<Ctx> as( &c ); return middle(); }"
    case("a context is retained above everything that recalls it: nothing is said", None, None, 0, ["lint: ok", "!needs a"])
    case("nothing retains what is recalled, in a function nothing here calls: said, as entered from outside", top,
         "int top( void ) { return middle(); }", 0, ["1 function nothing of this program calls that need a context retained", "top needs a Ctx retained"])
    case("main needs a context and retains none: refused", top, "int main( void ) { return middle(); }", 1, ["main needs a Ctx retained"])
    case("main retains it first: accepted", top, "int main( void ) { Ctx c = { 1 }; retain<Ctx> as( &c ); return middle(); }", 0, ["lint: ok", "!needs a"])
    case("a call that needs the context comes before it is retained: the need goes on up", top,
         "int main( void ) { int early = middle(); Ctx c = { 1 }; retain<Ctx> as( &c ); return middle() + early; }", 1, ["main needs a Ctx retained"])
    case("what was recalled is kept in a field: refused", top, top + "\nstruct Holds { Ctx* held; void take( void ) { held = recall<Ctx>(); } };", 1,
         ["what was recalled is kept in a field or a global"])
    case("what a function gives back from a recall is kept in a static: refused", top,
         top + "\nCtx* now( void ) { return recall<Ctx>(); }\nvoid take( void ) { static Ctx* held = now(); (void)held; }", 1, ["what was recalled is kept in `held`"])
    case("a value read from what was recalled is not the context kept", top, top + "\nstruct Copies { int n; void take( void ) { n = recall<Ctx>()->n; } };", 0, ["lint: ok"])
    case("what is recalled is pointed elsewhere: refused", "int deep( void ) { return recall<Ctx>()->n; }",
         "int deep( void ) { static Ctx other = { 2 }; recall<Ctx>() = &other; return 0; }", 1, ["what is recalled is pointed elsewhere"])
    case("the frames above are walked: refused", "int deep( void ) { return recall<Ctx>()->n; }",
         "int deep( void ) { return retain<Ctx>::begin()->n + recall<Ctx>()->n; }", 1, ["the frames above are walked"])
    case("a retain that is a static: refused", top, "int top( void ) { static Ctx c = { 1 }; static retain<Ctx> as( &c ); return middle(); }", 1,
         ["a retain of Ctx that is not a local"])
    case("a retain that is a field: refused", top, top + "\nstruct Has { retain<Ctx> kept; };", 1, ["a retain of Ctx that is not a local"])
    case("what is retained is also handed to what recalls it: refused", top,
         "int with( Ctx& c ) { return c.n + deep(); }\nint top( void ) { Ctx c = { 1 }; retain<Ctx> as( &c ); return with( c ); }", 1,
         ["what is retained as the Ctx is also handed to with"])
    case("what is proved recalls a context: refused", "inline bool same_checked(",
         "struct Ctx;\ninline bool asks( void ) { return retained<Ctx>(); }\ninline bool same_checked(", 1, ["reader.h:", "Ctx is asked for by retained"])
    case("a file that cannot be read whole: refused, and nothing said of it",
         '#include <signal.h>', '#include <signal.h>\n#include "nowhere.h"', 1, ["could not be read whole", "weak/use.cc"])


def lean_words():
    """A C++ name that is a word of Lean's is written escaped (cxxtypes.LEAN_WORDS): a definition named
    by each, so written, is read by Lean; and seal, written bare, is not (a method named seal, a
    consumer's, 2026-12-08: prover/FINDINGS.md, 2026-12-17)."""
    sys.path.insert(0, HERE)
    from cxxtypes import LEAN_WORDS, lean_name
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "Words.lean")
        open(path, "w").write("".join("def %s (me : Nat) : Nat := me\n" % lean_name(w) for w in sorted(LEAN_WORDS)))
        r = subprocess.run([LEAN, path], capture_output=True, text=True)
        check("every word of Lean's listed, escaped, names a definition", r.returncode == 0, r.stdout[-300:] + r.stderr[-300:])
        open(path, "w").write("def seal (me : Nat) : Nat := me\n")
        r = subprocess.run([LEAN, path], capture_output=True, text=True)
        check("seal, bare, names no definition, and it is listed", r.returncode != 0 and "seal" in LEAN_WORDS, r.stdout[-200:])


def parse_program():
    """Parse.lean as prove.sh compiles it, and the directory of the library it imports: prove.sh's cache
    entry (PROVER_CACHE), made by a run of prove.sh on no class where it is not made yet."""
    with tempfile.TemporaryDirectory() as d:
        r = subprocess.run(["sh", os.path.join(HERE, "prove.sh")], capture_output=True, text=True, env=dict(os.environ, DOMAIN=d))
    texts = b"".join(open(os.path.join(HERE, f), "rb").read() for f in
                     ("ProocCore.lean", "Prooc.lean", "Network.lean", "NetworkFacts.lean", "Frames.lean", "Cxx.lean", "Audit.lean", "Parse.lean"))
    key = hashlib.sha256(texts + subprocess.run([LEAN, "--version"], capture_output=True, check=True).stdout).hexdigest()[:16]
    cache = os.path.join(os.environ["PROVER_CACHE"], key)
    if not os.access(os.path.join(cache, "parse"), os.X_OK):
        raise SystemExit("test_prooc: prove.sh made no parse program in %s: %s" % (cache, (r.stdout + r.stderr)[-300:]))
    return os.path.join(cache, "parse"), cache


def allowlist_cases():
    """What a proof file may say (allowlist.py; docs/QUEUE.md items 78 and 81): each refused form refused,
    by Lean's own parser and the lists, before Lean elaborates it; each way a refused command might hide
    (a string, a «» name, a comment, a number before it, Lean's recovery after an error) read as Lean
    reads it; what the proofs say allowed; and the lists as prover/README.md shows them."""
    program, lib = parse_program()
    env = dict(os.environ, LEAN_PATH=lib, PATH=os.path.dirname(os.path.abspath(LEAN)) + os.pathsep + os.environ.get("PATH", ""),
               LEAN_SYSROOT=subprocess.run([LEAN, "--print-prefix"], capture_output=True, text=True).stdout.strip())
    readme = open(os.path.join(HERE, "README.md"), encoding="utf-8").read()
    table = subprocess.run([sys.executable, os.path.join(HERE, "allowlist.py"), "--table"], capture_output=True, text=True).stdout
    check("allow-list: prover/README.md shows the lists as allowlist.py holds them (allowlist.py --table)", table and table in readme,
          "README.md, *What a proof file may say*: paste `python prover/allowlist.py --table`")
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "gen"))
        open(os.path.join(d, "gen", "GaugeOwed.lean"), "w").write("")

        def said(text, *flags):
            open(os.path.join(d, "P.lean"), "w").write(text)
            r = subprocess.run([sys.executable, os.path.join(HERE, "allowlist.py"), "--parse", program] + list(flags) + ["P.lean"],
                               capture_output=True, text=True, cwd=d, env=env)
            return r.returncode, r.stdout + r.stderr

        head = "import GaugeOwed\nnamespace Gauge\n"
        tail = "theorem t : True := trivial\nend Gauge\n"
        for name, text, why in [
            ("a new syntax", "syntax \"go\" : tactic\n", "`Lean.Parser.Command.syntax`: a command"),
            ("a macro that writes a stamp", "macro \"stamp\" : command => `(#eval (IO.FS.writeFile \"build/Gauge.lean.key\" \"\" : IO Unit))\nstamp\n", "`Lean.Parser.Command.macro`: a command"),
            ("macro_rules", "macro_rules | `(tactic| trivial) => `(tactic| rfl)\n", "`Lean.Parser.Command.macro_rules`: a command"),
            ("an elaborator", "elab \"go\" : term => return default\n", "`Lean.Parser.Command.elab`: a command"),
            ("elab_rules", "elab_rules : tactic | `(tactic| trivial) => pure ()\n", "`Lean.Parser.Command.elab_rules`: a command"),
            ("run_cmd", "run_cmd pure ()\n", "`Lean.runCmd`: a command"),
            ("#eval", "#eval 1\n", "`Lean.Parser.Command.eval`: a command"),
            ("another # command, #print", "#print axioms t\n", "`Lean.Parser.Command.printAxioms`: a command"),
            ("initialize", "initialize pure ()\n", "`Lean.Parser.Command.initialize`: a command"),
            ("a meta definition", "meta def m : Nat := 1\n", "`Lean.Parser.Command.meta`: syntax"),
            ("an unsafe definition", "unsafe def u : Nat := 1\n", "`Lean.Parser.Command.unsafe`: syntax"),
            ("a partial definition", "partial def p (n : Nat) : Nat := p n\n", "`Lean.Parser.Command.partial`: syntax"),
            ("an attribute not listed, of a definition", "@[implemented_by t] def f : Nat := 1\n", "an attribute not on the list"),
            ("an attribute not listed, by the command", "attribute [instance] t\n", "`Lean.Parser.Attr.instance`: syntax"),
            ("a set_option not listed", "set_option debug.skipKernelTC true in\n", "a set_option not on the list"),
            ("an instance, not listed", "instance : Inhabited Nat := ⟨0⟩\n", "`Lean.Parser.Command.instance`: syntax"),
            ("unsafe as a term", "def f : Nat := unsafe (unsafeCast 0)\n", "`Lean.Parser.Term.unsafe`: syntax"),
            ("run_tac, a program run as a tactic", "theorem r : True := by run_tac pure ()\n", "`Lean.Parser.Tactic.runTac`: syntax"),
            ("by_elab, a program run as a term", "def b : Nat := by_elab return default\n", "`Lean.byElab`: syntax"),
            ("include_str, a file read", "def i := include_str x\n", "`Lean.includeStr`: syntax"),
            ("idbg, a socket opened", "def g : Nat := idbg 1; 2\n", "`Lean.Parser.Term.idbg`: syntax"),
            # ways a refused command might hide from a reading of the text: Lean's parser reads it as Lean does
            ("#eval after a string with a comment's mark in it", "def s := \"--\" #eval 1\n", "`Lean.Parser.Command.eval`: a command"),
            ("#eval after a «» name with a comment's mark in it", "def «s--» := 1 #eval 1\n", "`Lean.Parser.Command.eval`: a command"),
            ("#eval between characters that would open a «» name", "def c := '«' #eval 1\ndef e := '»'\n", "`Lean.Parser.Command.eval`: a command"),
            ("#eval after a nested comment closes", "/- /- -/ -/ #eval 1\n", "`Lean.Parser.Command.eval`: a command"),
            ("initialize after a number, `0xfinitialize`", "def n := 0xfinitialize pure ()\n", "`Lean.Parser.Command.initialize`: a command"),
            ("macro after a dot of its own, `..macro`", "def n := x..macro\n", "Lean's parser does not read it as Lean would"),
            # (the fresh review of QUEUE 78, 2026-12-17: each a command to Lean, where the text's model read a name's tail)
            ("macro_rules right after a «» name, `«a»macro_rules`", "def b := «a»macro_rules | `(tactic| rfl) => `(tactic| rfl)\n", "`Lean.Parser.Command.macro_rules`: a command"),
            ("macro_rules after a number's dot, `1.macro_rules`, where Lean resumes after the error",
             "def b := 1.macro_rules | `(tactic| rfl) => `(tactic| rfl)\n", "`Lean.Parser.Command.macro_rules`: a command"),
            # (the Fable review of 2026-12-18, 6; QUEUE item 94: each passed the list on 35ce532, and Lean ran
            # its #eval: a comment's mark right after a token that takes its first character)
            ("#eval after `<--` on one line (the review's gate-2)",
             "def sneak : Id Int := do let x <-- (0 : Int); pure x #eval (IO.println \"!!! HIDDEN CODE RAN, PROOF STILL PROVED !!!\")\n",
             "`Lean.Parser.Command.eval`: a command"),
            ("#eval after `<--`, with no string (the review's gate-scratch/g.lean, its string taken out)",
             "def z : Id Nat := do let x <-- pure 0; pure x #eval (40 + 2 : Nat)\n", "`Lean.Parser.Command.eval`: a command"),
            ("planted: #eval after `//-`, a block comment's mark to a reading of the text, `//` and `-` to Lean",
             "def w : Nat := 7 //- 0 #eval (40 + 2 : Nat) -- -/\n", "`Lean.Parser.Command.eval`: a command"),
            ("planted: #eval after `\\/-`, Or's token and `-` to Lean",
             "def v (a b : Prop) : Prop := a \\/- b #eval (50 + 5 : Nat) -- -/\n", "`Lean.Parser.Command.eval`: a command"),
            # (the fresh review of QUEUE items 89 to 95, 2026-12-18, construct 5: no refused word, and Lean ran
            # its IO: a world made by `sorry`, then run by `native_decide`, before the audit saw either)
            ("a world made by sorry, run by native_decide (the fresh review's c5-allow)",
             "theorem same : Unit = IO.RealWorld := sorry\ndef world : Void IO.RealWorld := Void.mk (cast same ())\n"
             "def ran : Bool := match (IO.println \"4242\" : IO Unit) world with | EST.Out.ok _ _ => true | EST.Out.error _ _ => true\n"
             "theorem done : ran = true := by native_decide\n", "`Lean.Parser.Term.sorry`: syntax"),
            ("the same, its native_decide", "theorem done : True := by native_decide\n", "`Lean.Parser.Tactic.nativeDecide`: syntax"),
            ("planted: compiled code trusted by name, `Lean.ofReduceBool`",
             "def ran : Bool := true\ntheorem done : ran = true := Lean.ofReduceBool ran true rfl\n", "`Lean.ofReduceBool`: a name"),
            ("planted: `admit`", "theorem a : 1 = 2 := by admit\n", "`Lean.Parser.Tactic.tacticAdmit`: syntax"),
            # (QUEUE item 81: what a list of the text's words let pass, refused because it is not on the list)
            ("planted: decide run as compiled code, `decide +native`", "theorem n : True := by decide +native\n", "`Lean.Parser.Tactic.posConfigItem`: syntax"),
            ("planted: the same by its configuration, `(config := { native := true })`",
             "theorem n : True := by decide (config := { native := true })\n", "a tactic's configuration not in its listed form"),
            ("planted: a string literal", "def s := \"a\"\n", "`str`: syntax"),
            ("planted: a private theorem", "private theorem p : True := trivial\n", "`Lean.Parser.Command.private`: syntax"),
            ("planted: an example", "example : True := trivial\n", "`Lean.Parser.Command.example`: syntax"),
            ("planted: open, hiding", "open Nat hiding add\n", "`Lean.Parser.Command.openHiding`: syntax"),
            ("planted: a scoped notation", "scoped notation \"zero\" => (0 : Nat)\n", "`Lean.Parser.Command.notation`: a command"),
            ("planted: #exit, where Lean stops", "#exit\n", "`Lean.Parser.Command.exit`: a command"),
            ("planted: a header with `prelude`", "", "`prelude`: a header"),
            # (the review of QUEUE 104, 5: a listed name for the whole configuration, a def that may say native := true)
            ("a configuration by a def's name, `(config := contextual)` (the review of QUEUE 104, 5)",
             "def contextual : Lean.Parser.Tactic.DecideConfig := { native := true }\ntheorem t : 10 < 20 := by decide (config := contextual)\n",
             "a tactic's configuration not in its listed form"),
            ("planted: the same, as `{ contextual with contextual := true }`",
             "theorem t : 10 < 20 := by decide (config := { contextual with contextual := true })\n", "a tactic's configuration not in its listed form")]:
            code, out = said(("prelude\n" if "prelude" in name else head) + text + tail, "--any-import")
            check("allow-list: %s: refused before Lean elaborates it" % name, code == 1 and why in out, out[-300:])
        code, out = said("import Lean\n" + tail)
        check("allow-list: an import of Lean's own: refused", code == 1 and "import Lean: not the prover's library" in out, out[-300:])
        os.makedirs(os.path.join(d, "proofs"))
        open(os.path.join(d, "proofs", "Lean.lean"), "w").write("")       # (the review of QUEUE 104, 6)
        code, out = said("import Lean\n" + tail)
        check("allow-list: an import of Lean's own, with a proofs/Lean.lean beside it: refused", code == 1 and "import Lean: not the prover's library" in out, out[-300:])
        for name, text in [
            ("a refused word in a comment, nested", "/- /- #eval 1 -/ macro -/\n-- syntax\n/-- elab -/\n"),
            ("comments after a space, a line's end and a comment's end", "def k := 1 -- macro\n/- a -/-- syntax\n/- b -//- elab -/\n"),
            ("a word of Lean's escaped, and a name's part (`«seal»`, `Ops.seal`, `x.seal`)", "def «seal» := 1\ndef y := Network.Ops.seal\ndef z := x.seal\n"),
            ("names that hold a word (`is_macro`, `α_elab`, `syntax'`)", "def is_macro := 1\ndef α_elab := 1\ndef syntax' := 1\n"),
            # (refused by the list of the text's words, QUEUE 78's review; to Lean's parser a projection, no command)
            ("a word after a dot after a parenthesis, `(x).macro_rules`: a projection", "def b := (x).macro_rules\n"),
            ("a comment's mark right after a name, `x--c`: a comment to Lean", "def k := 1 --c\ndef j := k--c\n"),
            ("the listed attributes and options", "@[simp, reducible] def f := 1\nattribute [-simp] f\nset_option maxHeartbeats 400000 in\nset_option linter.unusedVariables false\n"),
            ("variable, include, open ... in, section", "section\nvariable {T : Type} [h : Inhabited T]\ninclude h\nopen Nat in\ntheorem u : True := trivial\nend\n"),
            ("a configuration listed", "theorem c : True := by simp (config := { contextual := true })\n")]:
            code, out = said(head + text + tail)
            check("allow-list: %s: allowed" % name, code == 0, out[-300:])
        proofs = [os.path.join("proofs", p) for p in sorted(os.listdir(os.path.join(HERE, "proofs"))) if p.endswith(".lean")]
        r = subprocess.run([sys.executable, os.path.join(HERE, "allowlist.py"), "--parse", program] + proofs,
                           capture_output=True, text=True, cwd=HERE, env=env)
        check("allow-list: every proof of the prover's own (%d) says only what it allows" % len(proofs), r.returncode == 0, r.stdout[-300:])

TERMS = """#pragma once
#include <cstdint>
#include <utility>
#include "strong/term.h"
class A {
public:
  A() noexcept { %s }
  Strong::Term send( const Strong::Term& given ) noexcept { return Strong::seal( key, Strong::pub( count ), given ); }
%s
  bool invariant() const { return true; }
private:
  Strong::Term key;
  uint64_t count;
};
"""
TERM_CTOR = "key = Strong::key(); count = 0;"


def terms():
    """A Strong::Term (trusted/term.h) is read as Network.Term, and nothing is done to one but by
    term.h's functions (Network.Ops): each other way of reaching one is refused, saying so; and a term
    the constructor leaves unassigned is refused as any field is. (Seen red 2026-12-12: with
    reader.term_uses answering nothing, each of the first seven was refused, but not as a term, so
    its message did not say what was wrong; with the constructor's check of what it assigns taken
    out, the last was read.)"""
    for name, extra, ctor, expect in [
            ("a term compared", "  bool same( const Strong::Term& t ) const noexcept { return t == key; }", TERM_CTOR, "a Strong::Term compared"),
            ("a term's kind()", "  uint64_t k() const noexcept { return key.kind(); }", TERM_CTOR, "`kind`, a Strong::Term's own"),
            ("a term's n()", "  uint64_t n() const noexcept { return key.n(); }", TERM_CTOR, "`n`, a Strong::Term's own"),
            ("a term's part()", "  Strong::Term p() const noexcept { return key.part( 0 ); }", TERM_CTOR, "`part`, a Strong::Term's own"),
            ("Term::make", "  Strong::Term m() const noexcept { return Strong::Term::make( Strong::Term::PUB, 1 ); }", TERM_CTOR, "`make`, a Strong::Term's own"),
            ("a term's address", "  bool a() const noexcept { const Strong::Term* p = &key; return p != nullptr; }", TERM_CTOR, "the address of a Strong::Term"),
            ("a term handed to a function not term.h's", "  void s( Strong::Term t ) noexcept { std::swap( key, t ); }", TERM_CTOR, "handed to `swap`"),
            ("a term the constructor leaves unassigned", "", "count = 0;", "does not assign key")]:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "A.hpp")
            open(path, "w").write(TERMS % (ctor, extra))
            r = subprocess.run([sys.executable, os.path.join(HERE, "prooc.py"), path, "--class", "A", "-o", os.path.join(d, "gen")],
                               capture_output=True, text=True)
            check("term: refused: " + name, r.returncode == 2 and expect in r.stderr and not os.path.exists(os.path.join(d, "gen")),
                  "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))
    with tempfile.TemporaryDirectory() as d:        # and what is not refused: read as Network.Ops
        path = os.path.join(d, "A.hpp")
        open(path, "w").write(TERMS % (TERM_CTOR, ""))
        r = subprocess.run([sys.executable, os.path.join(HERE, "prooc.py"), path, "--class", "A", "-o", os.path.join(d, "gen")],
                           capture_output=True, text=True)
        model = open(os.path.join(d, "gen", "AModel.lean")).read() if r.returncode == 0 else ""
        check("term: read as Network.Term, each call of term.h's as Network.Ops's",
              "import Network" in model and "key : Network.Term" in model
              and "(Network.Ops.«seal» me.key (Network.Ops.pub me.count) «given»)" in model,
              "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))



CIPHERS = """#pragma once
#include <cstdint>
#include <utility>
#include "strong/term.h"
class A {
public:
  A() noexcept { %s }
  Strong::Term send( const Strong::Term& given ) noexcept { Strong::Term body = given; cipher.seal( count, body ); return body; }
%s
  bool invariant() const { return true; }
private:
  Strong::Cipher cipher;
  uint64_t count;
  Strong::Term kept;
};
"""
CIPHER_CTOR = "cipher = Strong::Cipher(); count = 0; kept = Strong::pub( 0 );"


def ciphers():
    """A Strong::Cipher (trusted/term.h, G4) is an opaque handle: made once by the constructor, then
    only sealed and opened with, in place, in a term of the method's own; read as the key it holds,
    each use as Network.Ops's. Each other way of reaching one is refused, saying so. (Seen red
    2026-12-14: with cipher_call's refusal of a method other than seal and open taken out, the first
    was refused but not as a cipher; with its refusal of what is lent taken out, the third was read.)"""
    for name, extra, ctor, expect in [
            ("a handle assigned outside the constructor", "  void r() noexcept { cipher = Strong::Cipher(); }", CIPHER_CTOR,
             "a Strong::Cipher's `operator=`"),
            ("a handle the constructor leaves unassigned", "", "count = 0; kept = Strong::pub( 0 );", "does not assign cipher"),
            ("a field lent to the handle", "  void o() noexcept { cipher.seal( 1, kept ); }", CIPHER_CTOR,
             "a term lent to the cipher that is not a term local or parameter"),
            ("a handle lent to a method", "  void s( [[maybe_unused]] const Strong::Cipher& c ) noexcept {}", CIPHER_CTOR, "a Strong::Cipher other than a field"),
            # G5: an end compared whole only by an `operator==` that is `= default`
            ("an operator== written out", "  bool operator==( const A& o ) const noexcept { return count == o.count; }", CIPHER_CTOR,
             "an operator"),
            ("a handle compared in the end's own code", "  bool same() const noexcept { return cipher == cipher; }", CIPHER_CTOR,
             "a Strong::Cipher's `operator==`"),
            # the key beside a handle (docs/reviews/2026-12-15-codex-trusted-part.md, N2): seen read before the refusal
            ("the key beside a handle", "  Strong::Term k() const noexcept { return Strong::key(); }", CIPHER_CTOR,
             "Strong::key() in a class that holds a Strong::Cipher")]:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "A.hpp")
            open(path, "w").write(CIPHERS % (ctor, extra))
            r = subprocess.run([sys.executable, os.path.join(HERE, "prooc.py"), path, "--class", "A", "-o", os.path.join(d, "gen")],
                               capture_output=True, text=True)
            check("cipher: refused: " + name, r.returncode == 2 and expect in r.stderr and not os.path.exists(os.path.join(d, "gen")),
                  "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))
    with tempfile.TemporaryDirectory() as d:        # and what is not refused: the key, and Network.Ops
        path = os.path.join(d, "A.hpp")
        open(path, "w").write(CIPHERS % (CIPHER_CTOR, "  bool o( const Strong::Term& got ) noexcept { Strong::Term b = got; bool ok = cipher.open( 0, b ); return ok; }\n"
                                         "  bool operator==( const A& ) const noexcept = default;"))
        r = subprocess.run([sys.executable, os.path.join(HERE, "prooc.py"), path, "--class", "A", "-o", os.path.join(d, "gen")],
                           capture_output=True, text=True)
        model = open(os.path.join(d, "gen", "AModel.lean")).read() if r.returncode == 0 else ""
        check("cipher: read as the key it holds, sealing and opening as Network.Ops's",
              "cipher : Network.Term" in model and "cipher := (Network.Ops.key)" in model
              and "(Network.Ops.«seal» me.cipher (Network.Ops.pub me.count) body)" in model
              and "Network.Ops.opened_in me.cipher" in model,
              "(exit %d) %s" % (r.returncode, r.stderr.strip()[-300:]))

# where the sample's two ends were read from (from/Sender, from/Receiver): exchange_claims.py binds them there
ENDS_FILES = ["--file", "Sender=" + os.path.join(HERE, "sample", "exchange", "sender.h"),
              "--file", "Receiver=" + os.path.join(HERE, "sample", "exchange", "receiver.h"),
              "--named", "Sender=Post::Sender", "--named", "Receiver=Post::Receiver"]     # (the sample's ends are of its domain, Post)


def at_file_scope(text):
    """A sample's text with its namespace (its domain) taken off: for a case that makes a class or a program
    of its own from that text, where the class stands at file scope as it did."""
    m = re.search(r"^namespace \w+ \{\n\n", text, re.M)
    assert m and text.endswith("\n}\n"), "a sample in no namespace"
    return text[:m.start()] + text[m.end():-3]


def exchange_claims_cases():
    """A claims file of an exchange (model/runs.h) is read by exchange_claims.py, and what it does not
    read is refused, saying where and why, and nothing is written: each case is the sample's own file
    (claims/Sender_Receiver.claims.cpp) with one thing changed. And the file as it stands is read."""
    real = open(os.path.join(HERE, "claims", "Sender_Receiver.claims.cpp")).read()
    span = real[real.index('#include "runs.h"'):real.index("HOLDS( w.sealed_once( Strong::key() ) );") + 41]
    again = """        Post::Receiver r = w.b();
        r.receive( from, t );"""
    for name, old, new, expect in [
            ("an end changed in a loop, made outside it", "      for ( uint64_t from : all<uint64_t>() ) {\n" + again,
             "      Post::Receiver r = w.b();\n      for ( uint64_t from : all<uint64_t>() ) {\n        r.receive( from, t );",
             "changes an end made outside the loop"),
            ("a method that changes an end, in an expression", "        r.receive( from, t );\n        HOLDS(",
             "        HOLDS( r.receive( from, t ) == Strong::pub( 0 ) );\n        HOLDS(", "a method that is not const"),
            ("runs of other ends than the file's", "HOLDS( w.sealed_once( Strong::key() ) );", "HOLDS( true );\n  }\n  for ( const Run<Post::Receiver, Post::Sender>& v : runs<Post::Receiver, Post::Sender>() ) {\n    HOLDS( true );",
             "runs of other ends"),
            ("a literal whose width nothing says", "HOLDS( w.sealed_once( Strong::key() ) );", "HOLDS( 1 );", "a literal whose width"),
            ("a term made other than by term.h's functions", "HOLDS( w.sealed_once( Strong::key() ) );",
             "HOLDS( w.sealed_once( Strong::Term::make( Strong::Term::SECRET, 0 ) ) );", "a call this does not read: of `make`"),
            ("has( list, t ) of a list not a run's", "HOLDS( w.sealed_once( Strong::key() ) );",
             "HOLDS( has( std::vector<Strong::Term>(), Strong::key() ) );", "of a list that is not a run's"),
            ("a run's list outside a loop or has()", "HOLDS( w.sealed_once( Strong::key() ) );",
             "HOLDS( w.seen().empty() );", "a call this does not read"),
            ("every term the network knows, outside a loop over it", "HOLDS( w.sealed_once( Strong::key() ) );",
             "HOLDS( has( w.known(), Strong::key() ) );", "of a list that is not a run's"),
            ("names: a class of an end's spelling, the claims file's own (was read as the end; fresh review, 2026-12-16)",
             '#include "runs.h"\n', '#include "runs.h"\nnamespace r { class Sender { public: int x; }; }\n',
             "namespace `r` at file scope"),
            ("names: a HOLDS of the claims file's own, not forall.h's (was read as it; fresh review, 2026-12-16)",
             span, span.replace("#include \"runs.h\"\n", "#include \"runs.h\"\nnamespace q { inline void HOLDS( bool holds ) { (void)holds; } }\n")
             .replace("HOLDS( w.sealed_once( Strong::key() ) );", "q::HOLDS( w.sealed_once( Strong::key() ) );"), "REFUSED"),
            ("a cast in an exchange's claim (was read as nothing: docs/QUEUE.md item 69)",
             "      for ( uint64_t from : all<uint64_t>() ) {\n        Post::Receiver r = w.b();\n        r.receive( from, t );\n        HOLDS( r == w.b() );",
             "      for ( uint64_t from : all<uint64_t>() ) {\n        Post::Receiver r = w.b();\n        r.receive( from, t );\n        HOLDS( static_cast<uint8_t>( from ) != 7 || from < 1000 );",
             "a conversion of"),
            ("a literal made a bool, compared with a number (was read as the literal: item 69's review)",
             "HOLDS( r.last() == Strong::pub( 7 ) && r.replies_to() == 5 );",
             "HOLDS( r.last() == Strong::pub( 7 ) && r.replies_to() == (bool)5 );", "a conversion of"),
            ("a loop over all<bool>() in an exchange's claims (not yet)", "      for ( uint64_t from : all<uint64_t>() ) {\n        Post::Receiver r = w.b();\n        r.receive( from, t );\n        HOLDS( r == w.b() );",
             "      for ( bool from : all<bool>() ) {\n        Post::Receiver r = w.b();\n        r.receive( 1, t );\n        HOLDS( from || r == w.b() );", "not yet: a bool")]:
        assert real.count(old) == 1, name
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "Sender_Receiver.claims.cpp")
            open(path, "w").write(real.replace(old, new))
            for m in ("Sender.tree", "Receiver.tree"):     # what it reads of its ends: their trees alone
                shutil.copy(os.path.join(HERE, "gen", m), d)
            r = subprocess.run([sys.executable, os.path.join(HERE, "exchange_claims.py"), path, "--ends", "Sender", "Receiver", *ENDS_FILES,
                                "-I" + os.path.join(HERE, "model"), "-I" + os.path.join(HERE, "sample"), "-o", d],
                               capture_output=True, text=True)
            check("exchange claims: refused: " + name,
                  r.returncode != 0 and "REFUSED" in r.stderr and expect in r.stderr
                  and not os.path.exists(os.path.join(d, "Sender_ReceiverClaimsOwed.lean")),
                  "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))
    # An end's method whose model is given fuel (a loop), called in a claim, is refused: as the end's tree
    # says (gen/C.tree, queue item 62), not its generated Lean, which here is not even present.
    with tempfile.TemporaryDirectory() as d:
        shutil.copy(os.path.join(HERE, "gen", "Sender.tree"), d)
        tree = open(os.path.join(HERE, "gen", "Receiver.tree")).read()
        at = tree.index('"name": "last"')
        open(os.path.join(d, "Receiver.tree"), "w").write(tree[:at] + tree[at:].replace('"fuel": false', '"fuel": true', 1))
        r = subprocess.run([sys.executable, os.path.join(HERE, "exchange_claims.py"), os.path.join(HERE, "claims", "Sender_Receiver.claims.cpp"),
                            "--ends", "Sender", "Receiver", *ENDS_FILES, "-I" + os.path.join(HERE, "model"), "-I" + os.path.join(HERE, "sample"), "-o", d],
                           capture_output=True, text=True)
        check("exchange claims: refused: an end's method with a loop, as its tree says (QUEUE item 62)",
              r.returncode != 0 and "Receiver.last has a loop" in r.stderr
              and not os.path.exists(os.path.join(d, "Sender_ReceiverClaimsOwed.lean")),
              "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))
    # Run alone, from its ends' saved trees and nothing else of gen/, it writes what gen/ holds, byte for
    # byte (as prove.sh runs it: from/Sender_Receiver says `codec Head`).
    with tempfile.TemporaryDirectory() as d:
        for m in ("Sender.tree", "Receiver.tree"):
            shutil.copy(os.path.join(HERE, "gen", m), d)
        r = subprocess.run([sys.executable, os.path.join(HERE, "exchange_claims.py"), os.path.join(HERE, "claims", "Sender_Receiver.claims.cpp"),
                            "--ends", "Sender", "Receiver", "--codec", "Head", *ENDS_FILES, "-I" + os.path.join(HERE, "model"), "-I" + os.path.join(HERE, "sample"), "-o", d],
                           capture_output=True, text=True)
        said = open(os.path.join(d, "Sender_ReceiverClaimsOwed.lean")).read() if r.returncode == 0 else ""
        check("exchange claims: run alone from its ends' trees, what gen/ holds (QUEUE item 62)",
              said == open(os.path.join(HERE, "gen", "Sender_ReceiverClaimsOwed.lean")).read(),
              "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))
        check("exchange claims: the sample's file read, each claim of every run Network.Reach makes",
              said.count("Network.Reach Sender_Receiver.sender Sender_Receiver.receiver") == 5 and "«what_is_sent_is_kept»" in said
              and "∀ «t» : Network.Term, Network.Knows «w».seen «t» →" in said,
              "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))


def fixed_windows():
    """A Strong::fixed<N, of> is a window of N bytes by its type (the PRELUDE says it, as
    trusted/subarray.h does): read at an index written out below N, so the model reads it with no failure,
    and its size() is N. Any other index is refused, not modelled."""
    reader = """#pragma once
#include <cstdint>
class A {
public:
  A() noexcept : n( 0 ) {}
  void f( Strong::fixed<4> d ) noexcept { n = d.at( 0 ); n = n + d.at( %s ); n = n + d.size(); }
  bool invariant() const { return true; }
private:
  uint64_t n;
};
"""
    for name, index, code, expect in [("an index below its length: read with no failure, and its size is its length", "3", 0, None),
                                      ("an index at its length: refused", "4", 2, "not written out below 4"),
                                      ("an index that is not written out: refused", "n", 2, "not written out below 4")]:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "A.hpp")
            open(path, "w").write(reader % index)
            r = subprocess.run([sys.executable, os.path.join(HERE, "prooc.py"), path, "--class", "A", "-o", os.path.join(d, "gen")],
                               capture_output=True, text=True)
            if code:
                check("fixed window: " + name, r.returncode == code and expect in r.stderr, "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))
            else:
                model = open(os.path.join(d, "gen", "AModel.lean")).read() if r.returncode == 0 else ""
                check("fixed window: " + name, "(Prooc.Bytes.byte d 3)" in model and "4#64" in model and "Prooc.Bytes.read" not in model,
                      "(exit %d) %s" % (r.returncode, r.stderr.strip()[-200:]))


def looping_asks():
    """A HOLDS may name what a const method that loops gives (course/mergesort's outOfOrder): its
    model takes fuel, as every method that loops does, and the statement says some fuel is enough,
    each call its own. Without it the statement does not type-check, and Lean refuses it (found
    2026-11-21, by the course's merge sort)."""
    klass = """#pragma once
#include <cstdint>
class C {
public:
  C() noexcept : n( 0 ) {}
  void set( uint64_t v ) noexcept { n = v; if ( n > 9 ) { n = 9; } }
  uint64_t steps() const noexcept { uint64_t k = 0; for ( uint64_t i = 0; i < n; i = i + 1 ) { k = k + 1; } return k; }
  bool invariant() const { return n <= 9; }
private:
  uint64_t n;
};
"""
    proof = """#include <cstdint>
#include "C.hpp"
#include "forall.h"
/* PROOF and PROVE: the words before REQUIREMENTS_v4, still read as CLAIM and HOLDS */
PROOF( steps_are_at_most_nine )
{
  C c;
  for ( uint64_t v : all<uint64_t>() ) {
    c.set( v );
    PROVE( c.steps() <= 9 && c.steps() <= 9 );
  }
}
"""
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, "C.hpp"), "w").write(klass)
        open(os.path.join(d, "C.claims.cpp"), "w").write(proof)
        gen, build = os.path.join(d, "gen"), os.path.join(d, "build")
        os.makedirs(build)
        steps = [[sys.executable, os.path.join(HERE, "prooc.py"), os.path.join(d, "C.hpp"), "--class", "C", "-o", gen],
                 [sys.executable, os.path.join(HERE, "claims.py"), os.path.join(d, "C.claims.cpp"), "--class", "C", "--named", "C",
                  "--file", "C=" + os.path.join(d, "C.hpp"), "-I" + d, "-I" + os.path.join(HERE, "model"), "-o", gen]]
        for f in ["ProocCore.lean", "Prooc.lean"]:
            shutil.copy(os.path.join(HERE, f), build)
        for m in ["ProocCore", "Prooc", "CModel", "CClaimsOwed"]:      # (lean reads only what is under the directory it runs in)
            src = os.path.join("build", m + ".lean") if m.startswith("Prooc") else os.path.join("gen", m + ".lean")
            steps.append([LEAN, "-o", os.path.join("build", m + ".olean"), src])
        out = ""
        for step in steps:
            r = subprocess.run(step, capture_output=True, text=True, cwd=d, env=dict(os.environ, LEAN_PATH="build"))
            out = r.stdout + r.stderr
            if r.returncode != 0:
                break
        said = open(os.path.join(gen, "CClaimsOwed.lean")).read() if os.path.exists(os.path.join(gen, "CClaimsOwed.lean")) else ""
        check("a const method that loops, in a PROVE: some fuel is enough, each call its own, and Lean takes the statement",
              r.returncode == 0 and "C.steps fuel" in said and re.search(r"∃ (fuel'\d+) r'\d+ (?!\1)(fuel'\d+) r'\d+,", said) is not None,
              "(exit %d) %s" % (r.returncode, out.strip()[-300:]))


def window_asks():
    """A HOLDS may hand a window to a const method (sample/exchange/head.h's same, by
    claims/Head.claims.cpp): the window is the loop's bytes, as a method changing the object takes
    it, and Lean takes the statement. Until 2026-12-12 an ask took numbers alone, and the claim
    was refused."""
    klass = """#pragma once
#include <cstdint>
#include "%s"
class W {
public:
  W() noexcept : n( 0 ) {}
  void load( Strong::fixed<4> d ) noexcept { n = d.at( 0 ); }
  uint64_t first( Strong::fixed<4> d ) const noexcept { if ( d.at( 0 ) == n ) { return 1; } return 0; }
  bool invariant() const { return true; }
private:
  uint64_t n;
};
""" % os.path.join(HERE, "trusted", "subarray.h")
    proof = """#include <cstdint>
#include <vector>
#include "W.hpp"
#include "forall.h"
CLAIM( a_loaded_window_is_first )
{
  for ( const std::vector<unsigned char>& b : every_bytes( 4 ) ) {
    W w;
    w.load( Strong::fixed<4>( b.data() ) );
    HOLDS( w.first( Strong::fixed<4>( b.data() ) ) == 1 );
  }
}
"""
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, "W.hpp"), "w").write(klass)
        open(os.path.join(d, "W.claims.cpp"), "w").write(proof)
        gen, build = os.path.join(d, "gen"), os.path.join(d, "build")
        os.makedirs(build)
        steps = [[sys.executable, os.path.join(HERE, "prooc.py"), os.path.join(d, "W.hpp"), "--class", "W", "-o", gen],
                 [sys.executable, os.path.join(HERE, "claims.py"), os.path.join(d, "W.claims.cpp"), "--class", "W", "--named", "W",
                  "--file", "W=" + os.path.join(d, "W.hpp"), "-I" + d, "-I" + os.path.join(HERE, "model"), "-o", gen]]
        for f in ["ProocCore.lean", "Prooc.lean"]:
            shutil.copy(os.path.join(HERE, f), build)
        for m in ["ProocCore", "Prooc", "WModel", "WClaimsOwed"]:
            src = os.path.join("build", m + ".lean") if m.startswith("Prooc") else os.path.join("gen", m + ".lean")
            steps.append([LEAN, "-o", os.path.join("build", m + ".olean"), src])
        out = ""
        for step in steps:
            r = subprocess.run(step, capture_output=True, text=True, cwd=d, env=dict(os.environ, LEAN_PATH="build"))
            out = r.stdout + r.stderr
            if r.returncode != 0:
                break
        said = open(os.path.join(gen, "WClaimsOwed.lean")).read() if os.path.exists(os.path.join(gen, "WClaimsOwed.lean")) else ""
        check("a window handed to a const method, in a HOLDS: the loop's bytes, and Lean takes the statement",
              r.returncode == 0 and re.search(r"W\.first [\w']+ \(b\) = some", said) is not None,
              "(exit %d) %s" % (r.returncode, out.strip()[-300:]))


FRAMES_USE = """#include <cstdint>
#include "frames.h"
#include "../strong/sender.h"
struct Codec {
  bool seal( uint64_t, const Strong::Term&, Strong::subarray<unsigned char*>, uint64_t& ) const noexcept { return false; }
  Strong::Opened open( Strong::subarray<const unsigned char*>, Strong::subarray<unsigned char*>, uint64_t&, Strong::Term& ) const noexcept { return Strong::Opened::NO; }
};
struct Other {
  Strong::Term act_gives( const Strong::Term& g ) const noexcept { return g; }
  void act( const Strong::Term& ) noexcept {}
  Strong::Term receive_gives( const Strong::Term& g ) const noexcept { return g; }
  void receive( const Strong::Term& ) noexcept {}
};
TEMPLATE
uint64_t step( FramedSender& s, const Strong::Frames<Codec>& f, Strong::subarray<unsigned char*> out ) noexcept
{
  uint64_t len = 0;
  BYPASS
  return f.act( s, Strong::pub( 1 ), out, len ) ? len : 0;
}
"""


def frames_cases():
    """The rule, an end's bytes only through Strong::Frames (trusted/frames.h; docs/QUEUE.md item 56, G4
    as superseded 2026-12-15), seen refusing: exchange.py --frames, an end that holds a handle of the
    cipher, or that takes a byte window; lint.py (FRAMED_ENDS), an end's act or receive called other
    than by the wrapper. And accepting the sample. (Seen red, 2026-12-15: with each refusal taken out,
    the first two were accepted, and the third linted ok.)"""
    sample = os.path.join(HERE, "sample")
    with tempfile.TemporaryDirectory() as d:
        gen = os.path.join(d, "gen")
        peek = os.path.join(d, "peeking.h")
        open(peek, "w").write(at_file_scope(open(os.path.join(sample, "frames", "sender.h")).read())
                              .replace('#include "../strong/term.h"', '#include "%s/strong/term.h"\n#include "%s/strong/subarray.h"' % (sample, sample))
                              .replace("class FramedSender", "class Peeking").replace("FramedSender()", "Peeking()")
                              .replace("  bool invariant() const", "  void peek( [[maybe_unused]] Strong::subarray<const unsigned char*> in ) noexcept {}\n\n  bool invariant() const"))
        # (planted beside the Fable review of 2c30391, finding 1: an end over Strong::Frames whose act says pre)
        expecting = os.path.join(d, "expecting.h")
        open(expecting, "w").write(at_file_scope(open(os.path.join(sample, "frames", "sender.h")).read())
                                   .replace('#include "../strong/term.h"', '#include "%s/strong/term.h"' % sample)
                                   .replace("class FramedSender", "class Expecting").replace("FramedSender()", "Expecting()")
                                   .replace("void act( [[maybe_unused]] const Strong::Term& given ) noexcept",
                                            "void act( [[maybe_unused]] const Strong::Term& given ) pre( count < 1000 )"))
        for f, c in (("frames/sender.h", "FramedSender"), ("frames/receiver.h", "FramedReceiver"), ("exchange/sender.h", "Sender"), (peek, "Peeking"),
                     (expecting, "Expecting"),
                     ("frames/red/leak.h", "FramedLeak"), ("frames/fields.h", "Fields")):
            cxx = {"FramedSender": "Framed::FramedSender", "FramedReceiver": "Framed::FramedReceiver", "Sender": "Post::Sender"}.get(c, c)
            r = subprocess.run([sys.executable, os.path.join(HERE, "prooc.py"), os.path.join(sample, f), "--class", cxx, "--as", c,
                                "--invariant-may-be-absent", "-o", gen], capture_output=True, text=True, cwd=HERE)
            check("frames: the generator reads %s" % c, r.returncode == 0, (r.stdout + r.stderr)[-300:])
        for a, expect, code in (("FramedSender", "exchange: wrote", 0),
                                ("Sender", "holds the key or a handle of the cipher (the rule: an end's bytes only through Strong::Frames", 1),
                                ("Peeking", "takes or gives a byte window (the rule: an end's bytes only through Strong::Frames)", 1),
                                # (docs/reviews/2026-12-15-fresh-review-frames.md, 1: its user's value's number as the nonce, in the clear)
                                ("FramedLeak", "FramedLeak calls secret or secret_number (a codec's alone", 1),
                                ("Expecting", "Expecting's act says pre( ... )", 1)):
            r = subprocess.run([sys.executable, os.path.join(HERE, "exchange.py"), a, "FramedReceiver", "--frames", "-o", gen],
                               capture_output=True, text=True)
            check("frames: exchange.py --frames of %s: %s" % (a, "accepted" if code == 0 else "refused"),
                  r.returncode == code and expect in r.stdout + r.stderr, (r.stdout + r.stderr)[-300:])
        # A part that holds the key, in an end's tree (docs/reviews/2026-12-15-codex-frames.md, 7): the end
        # is as FramedSender, and it uses a part that holds a handle of the cipher (Sender, as Keyed).
        def faked(name, like, part, of):
            k = treefile.read(open(os.path.join(gen, like + ".tree")).read())
            k.name = name
            u = treefile.read(open(os.path.join(gen, of + ".tree")).read())
            u.name = part
            k.uses[part] = u
            open(os.path.join(gen, name + ".tree"), "w").write(treefile.write(k))
        faked("Hiding", "FramedSender", "Keyed", "Sender")
        r = subprocess.run([sys.executable, os.path.join(HERE, "exchange.py"), "Hiding", "FramedReceiver", "--frames", "-o", gen],
                           capture_output=True, text=True)
        check("frames: exchange.py --frames of an end whose part holds the key: refused",
              r.returncode == 1 and "holds the key or a handle of the cipher, in its part Keyed" in r.stdout + r.stderr, (r.stdout + r.stderr)[-300:])
        # Round 7: the frame codec is the adopter's, owed nothing here: an exchange over the wrapper names
        # none, and one naming a codec is refused by the usage (`frames` alone in from/A_B).
        r = subprocess.run([sys.executable, os.path.join(HERE, "exchange.py"), "FramedSender", "FramedReceiver", "--frames", "Fields", "-o", gen],
                           capture_output=True, text=True)
        check("frames: exchange.py --frames naming a payload codec: refused (it is the adopter's)",
              r.returncode == 1 and "usage" in r.stdout + r.stderr, (r.stdout + r.stderr)[-300:])
        # A part that makes a secret of a number (fresh review, 1), in a plain end's model it imports: refused
        # without --frames too, as Knows relates no pub to a secret in any exchange.
        faked("Minting", "FramedSender", "Mint", "FramedLeak")     # (FramedLeak makes a secret of a number)
        r = subprocess.run([sys.executable, os.path.join(HERE, "exchange.py"), "Minting", "FramedReceiver", "-o", gen],
                           capture_output=True, text=True)
        check("exchange.py of an end whose part makes a secret of a number: refused",
              r.returncode == 1 and "Minting calls secret or secret_number, in its part Mint" in r.stdout + r.stderr, (r.stdout + r.stderr)[-300:])
        p = os.path.join(d, "p")
        os.makedirs(os.path.join(p, "strong"))
        os.makedirs(os.path.join(p, "weak"))
        os.makedirs(os.path.join(d, "inc"))
        for f in ("frames.h", "term.h", "subarray.h"):     # (the trusted files, as the system's: INCLUDE)
            shutil.copy(os.path.join(HERE, "trusted", f), os.path.join(d, "inc", f))
        open(os.path.join(p, "strong", "sender.h"), "w").write(at_file_scope(open(os.path.join(sample, "frames", "sender.h")).read())
                                                               .replace('#include "../strong/term.h"', '#include "term.h"'))
        for name, bypass, code, expect in (("through the wrapper alone: accepted", "", 0, "lint: ok"),
                                           ("the end's act called beside the wrapper: refused", "(void)s.act( Strong::pub( 2 ) );", 1,
                                            "FramedSender::act, a method of an end over Strong::Frames that changes it, named other than by the wrapper"),
                                           ("the end's receive called beside the wrapper: refused", "(void)s.receive( Strong::pub( 2 ) );", 1,
                                            "FramedSender::receive, a method of an end over Strong::Frames that changes it"),
                                           # (docs/reviews/2026-12-15-codex-frames.md, findings 2, 6 and 7)
                                           ("the end's act by a member pointer: refused", "auto p = &FramedSender::act; (void)( s.*p )( Strong::pub( 2 ) );", 1,
                                            "FramedSender::act, a method of an end over Strong::Frames that changes it"),
                                           ("the end copied, and the copy driven: refused", "FramedSender c = s; (void)f.act( c, Strong::pub( 2 ), out, len );", 1,
                                            "FramedSender, an end over Strong::Frames, copied or moved"),
                                           ("the end assigned a fresh one: refused", "s = FramedSender();", 1,
                                            "FramedSender::operator=, a method of an end over Strong::Frames that changes it"),
                                           ("a template calling act, handed the end: refused", "(void)poke( s );", 1,
                                            "a call of `act` in a template that may be an end's over Strong::Frames"),
                                           ("the wrapper driving an end not named: refused", "Other o; (void)f.act( o, Strong::pub( 2 ), out, len );", 1,
                                            "Strong::Frames::act drives `Other`, which is not an end named (FRAMED_ENDS)")):
            poke = "template <class X>\nStrong::Term poke( X& e ) noexcept { e.act( Strong::pub( 3 ) ); return Strong::pub( 0 ); }" if "poke" in bypass else ""
            open(os.path.join(p, "weak", "use.cc"), "w").write(FRAMES_USE.replace("BYPASS", bypass).replace("TEMPLATE", poke))
            r = subprocess.run([sys.executable, os.path.join(HERE, "lint.py")], capture_output=True, text=True,
                               env=dict(os.environ, SUBJECT=p, STRONG="strong", INCLUDE=os.path.join(d, "inc"), LINT_CACHE="off", FRAMED_ENDS="FramedSender"))
            check("frames: lint: " + name, r.returncode == code and expect in r.stdout + r.stderr, "(exit %d) %s" % (r.returncode, (r.stdout + r.stderr)[-400:]))


def others_keep_cases():
    """QUEUE 103, F1 (a), read alone (no Lean): the ends read (READ_ONLY=1), then exchange.py, of each case laid
    over the copy: an end's public or protected method that is not a step and changes it, or a constructor that
    takes something, refused; the sample's ends accepted (write_head leaves the end as it was). Each case was
    PROVED (r-f1, p103-f1, rv103-a) or read and accepted (rv103-ctor, rv103-take) before. A method that changes
    the end only by calling its steps is accepted when it hands them only what its user could (rv103-act2), and
    refused when it hands one something made of the end's fields (rv103-take)."""
    for what, case, expect in (
            ("the sample: accepted", None, "exchange: wrote"),
            ("review F1 (r-f1): a public rewind(): refused", "r-f1", "Sender's rewind, public and not const, changes the end"),
            ("review F1, planted (p103-f1): a public forget(): refused", "p103-f1", "Receiver's forget, public and not const, changes the end"),
            ("review of 103, A (rv103-a): a protected rewind(), called by a derived class: refused", "rv103-a",
             "Sender's rewind, protected and not const, changes the end"),
            ("review of 103 (rv103-ctor): a receiver made by a constructor that takes something: refused", "rv103-ctor",
             "Receiver has a constructor that takes something"),
            ("review of 6dcde06 (rv103-take), plain form: a take handing receive a term made of a field: refused", "rv103-take",
             "Receiver's take calls a step"),
            ("review of 6dcde06 (rv103-act2), plain form: a send calling act twice with what it was given: accepted", "rv103-act2",
             "exchange: wrote"),
            # (the Fable review of 2cf947c, round 3: each accepted on 2cf947c; the review's PROVED, in RED)
            ("fable3 3 (f3-only): an end read under `only`: refused", "f3-only", "Sender is read under `only`"),
            ("fable3 3, planted (f3-p-only): a receiver read under `only`, its forget() unread: refused", "f3-p-only",
             "Receiver is read under `only`"),
            ("fable3 7 (f3-oracle): a const stamp sealing with the end's cipher: refused", "f3-oracle",
             "Sender's stamp, public and not one of its steps"),
            ("fable3 7, planted (f3-p-oracle): a const stamp sealing by a private method: refused", "f3-p-oracle",
             "Sender's stamp, public and not one of its steps"),
            ("fable3 4 (f3-atom): act branching on is_pub( given ): refused", "f3-atom", "Sender's act asks is_pub of what its user hands it"),
            ("fable3 4, planted (f3-p-atom): a wire end's send branching on is_pair( given ): refused", "f3-p-atom",
             "Sender's send asks is_pair of what its user hands it")):
        with tempfile.TemporaryDirectory() as d:
            work = os.path.join(d, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            if case:
                fable(case)(work)
            env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="1")
            r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Head", "Sender", "Receiver"], capture_output=True, text=True, env=env)
            if r.returncode != 0:
                check("others keep: %s: the ends read" % what, False, (r.stdout + r.stderr)[-300:])
                continue
            # (the plain form, where take and send are not steps, for the cases of 6dcde06: in the wire form they are
            # steps, modelled whole, and a field read there is in the model)
            codec = [] if "plain form" in what else ["--codec", "Head"]
            r = subprocess.run([sys.executable, os.path.join(work, "exchange.py"), "Sender", "Receiver"] + codec + ["-o",
                                os.path.join(work, "gen")], capture_output=True, text=True)
            check("others keep: " + what, (r.returncode == 0) == (expect == "exchange: wrote") and expect in r.stdout + r.stderr,
                  "(exit %d) %s" % (r.returncode, (r.stdout + r.stderr)[-300:]))


WRAP = """#pragma once
#include <cstdint>
#include "../strong/term.h"
#include "frames/sender.h"

namespace Framed {

class Wrap
{
public:
  Wrap() noexcept : inner() {}

  Strong::Term act( const Strong::Term& given ) noexcept
  {
ACT
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    inner.receive( got );
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  bool invariant() const { return true; }

private:
  FramedSender inner;
};

}
"""


def end_as_part_cases():
    """An end of an exchange that has an end as a part (read alone, no Lean; the ends read, then exchange.py, as
    others_keep_cases): its receive may hand a part's step what the network hands it; its act may not hand a part
    what its user hands it (carries_only: what it would do with it is not read through the part)."""
    for what, act, expect in (
            ("an end's receive hands a part's step what the network hands it: accepted",
             "    return Strong::pair( Strong::pub( 0 ), given );", "exchange: wrote"),
            ("an end's act hands a part's steps what its user hands it: refused",
             "    Strong::Term sent = inner.act_gives( given );\n    inner.act( given );\n    return sent;",
             "Wrap's act hands on, or reads, what its user hands it (`given`)")):
        with tempfile.TemporaryDirectory() as d:
            work = os.path.join(d, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            open(os.path.join(work, "sample", "porter", "wrap.h"), "w").write(WRAP.replace("ACT", act))
            # (of its part's domain, Framed, since 2026-12-30: it reasons from FramedSender's model, which only a member may)
            open(os.path.join(work, "from", "Wrap"), "w").write("porter/wrap.h class Framed::Wrap\nuses FramedSender\n")
            env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="1")
            r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "FramedSender", "Wrap", "Receiver"], capture_output=True, text=True, env=env)
            if r.returncode != 0:
                check("an end as a part: %s: the ends read" % what, False, (r.stdout + r.stderr)[-300:])
                continue
            r = subprocess.run([sys.executable, os.path.join(work, "exchange.py"), "Wrap", "Receiver", "-o", os.path.join(work, "gen")],
                               capture_output=True, text=True)
            check("an end as a part: " + what, (r.returncode == 0) == (expect == "exchange: wrote") and expect in r.stdout + r.stderr,
                  "(exit %d) %s" % (r.returncode, (r.stdout + r.stderr)[-300:]))


ONE_END_USE = """#include <cstdint>
#include <optional>
#include <utility>
#include "../strong/sender.h"
struct Box { Sender s; };
struct Two { Sender s[1]; };
DECLS
Strong::Term step( Sender& s ) noexcept
{
  BYPASS
  return s.act( Strong::pub( 1 ) );
}
"""


def one_end_cases():
    """QUEUE 103, F1 (b): lint.py (EXCHANGE_ENDS) refuses a copy or a move of an end of an exchange of any
    form, or of what holds one, outside the claims files (CLAIMS); the sample's sender used in place is
    accepted. The review's cases (the fresh review of QUEUE 103, construct 3) among them, each linted ok
    and shown sealing nonce 0 twice under g++ before. (Seen red, 2026-12-18: with rules/one_end.py's
    refusals taken out, each linted ok.)"""
    copied = "which holds an end of an exchange, copied or moved"
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "p")
        for sub in ("strong", "weak", "claims"):
            os.makedirs(os.path.join(p, sub))
        os.makedirs(os.path.join(d, "inc"))
        for f in ("term.h", "subarray.h"):     # (the trusted files, as the system's: INCLUDE)
            shutil.copy(os.path.join(HERE, "trusted", f), os.path.join(d, "inc", f))
        open(os.path.join(p, "strong", "sender.h"), "w").write(at_file_scope(open(os.path.join(HERE, "sample", "exchange", "sender.h")).read())
                                                               .replace('#include "../strong/', '#include "'))
        copy = "Sender c = s; (void)c.act( Strong::pub( 2 ) );"
        for name, decls, bypass, where, code, expect in (
                ("used in place: accepted", "", "", "", 0, "lint: ok"),
                ("copied, and the copy driven: refused", "", copy, "", 1, "Sender, " + copied),
                ("moved: refused", "", "Sender m = static_cast<Sender&&>( s ); (void)m.act( Strong::pub( 2 ) );", "", 1, copied),
                ("handed by value: refused", "Strong::Term by_value( Sender e ) noexcept { return e.act( Strong::pub( 1 ) ); }",
                 "(void)by_value( s );", "", 1, copied),
                ("assigned a fresh one: refused", "", "s = Sender();", "", 1, "Sender::operator=, which holds an end"),
                # (the fresh review of QUEUE 103, construct 3: each linted ok on 524314d)
                ("review 1: copied into an aggregate, `Box b{ s }`: refused", "", "Box b{ s }; (void)b.s.act( Strong::pub( 2 ) );", "", 1,
                 "copied into a braced list"),
                ("review 2: a class holding an end copied: refused", "", "Box b{}; Box c = b; (void)c.s.act( Strong::pub( 2 ) );", "", 1,
                 "Box, " + copied),
                ("review 2: an array of one end, in a class, copied: refused", "", "Two t{}; Two u = t; (void)u.s[0].act( Strong::pub( 2 ) );",
                 "", 1, "Two, " + copied),
                ("review 2: a structured binding of a class holding an end: refused", "", "Box b{}; auto [e] = b; (void)e.act( Strong::pub( 2 ) );",
                 "", 1, "holds an end of an exchange"),
                ("review 2: a class holding an end assigned a fresh one: refused", "", "Box b{}; b = Box();", "", 1,
                 "Box::operator=, which holds an end"),
                ("review 3: a class derived from an end: refused", "struct D : Sender {};", "", "", 1, "a class derived from what holds an end"),
                ("review 4: a lambda capturing the end by value: refused", "",
                 "auto f = [s]() mutable { return s.act( Strong::pub( 2 ) ); }; (void)f();", "", 1, "a lambda that captures `s`"),
                ("review 4, planted: a lambda capturing by `=`: refused", "",
                 "auto f = [=]() mutable { return s.act( Strong::pub( 2 ) ); }; (void)f();", "", 1, "a lambda that captures `s`"),
                ("review 5: a function template of the program's handed the end: refused",
                 "template <typename T> T dup( const T& x ) { return x; }", "Sender c = dup( s ); (void)c.act( Strong::pub( 2 ) );", "", 1,
                 "dup, a function template, handed what holds an end"),
                ("review 6: a program file named *.claims.cpp, not under CLAIMS: refused", "", copy, "weak/x.claims.cpp", 1, "Sender, " + copied),
                ("review 7: std::swap of two ends: refused", "", "Sender t; std::swap( s, t );", "", 1, "swap, a function template, handed"),
                ("review 7: std::optional of an end: refused", "", "std::optional<Sender> o; o.emplace(); o.emplace();", "", 1,
                 "of a system header's template holding an end"),
                # (the Fable review of 2cf947c, finding 6, D/base: each linted ok on 2cf947c, and sealed nonce 0 twice under g++)
                ("fable3 6 (D/base): a lambda's init capture `[c = s]`: refused", "",
                 "auto f = [c = s]( const Strong::Term& t ) mutable { return c.act( t ); }; (void)f( Strong::pub( 2 ) );", "", 1,
                 "a lambda whose init capture `c = s` copies `s`"),
                ("fable3 6, planted: a second init capture, `[k = 1, c = s]`: refused", "",
                 "auto f = [k = 1, c = s]() mutable { return c.act( Strong::pub( k ) ); }; (void)f();", "", 1,
                 "a lambda whose init capture `c = s` copies `s`"),
                ("fable3 6 (D/base): the program's own class template holding an end, `Box<Sender> b = a`: refused",
                 "template <class T> struct Held { T v; };", "Held<Sender> a; Held<Sender> b = a; (void)b.v.act( Strong::pub( 2 ) );", "", 1,
                 "Held, " + copied),
                ("fable3 6, planted (D/lint1 c20): the program's own class template holding an end, assigned: refused",
                 "template <class T> struct Held { T v; };", "Held<Sender> a; Held<Sender> b; b = a;", "", 1,
                 "Held::operator=, which holds an end"),
                ("fable3 6 (D/base): a member of a class template handed the end, `Cloner<Sender>::clone( s )`: refused",
                 "template <class T> struct Cloner { static T clone( const T& x ) { T y = x; return y; } };",
                 "Sender c = Cloner<Sender>::clone( s ); (void)c.act( Strong::pub( 2 ) );", "", 1,
                 "clone, a member of a class template, handed"),
                ("fable3 6, planted (D/lint1 c04): a method of a class template's instance handed the end: refused",
                 "template <class T> struct Cloner { T again( const T& x ) { return x; } };",
                 "Cloner<Sender> k; Sender c = k.again( s ); (void)c.act( Strong::pub( 2 ) );", "", 1,
                 "again, a member of a class template, handed"),
                ("fable3 6: a lambda's init capture of a fresh end, `[c = Sender()]`: accepted", "",
                 "auto f = [c = Sender()]() mutable { return c.act( Strong::pub( 2 ) ); }; (void)f();", "", 0, "lint: ok"),
                ("copied in a claims file under CLAIMS: accepted", "", copy, "claims/x.claims.cpp", 0, "lint: ok")):
            for sub in ("weak", "claims"):
                for f in os.listdir(os.path.join(p, sub)):
                    os.remove(os.path.join(p, sub, f))
            text = ONE_END_USE.replace("DECLS", decls)
            if where:       # (the copy there; the use itself in place)
                open(os.path.join(p, where), "w").write(text.replace("BYPASS", bypass).replace("step(", "seen("))
                bypass = ""
            open(os.path.join(p, "weak", "use.cc"), "w").write(text.replace("BYPASS", bypass))
            r = subprocess.run([sys.executable, os.path.join(HERE, "lint.py")], capture_output=True, text=True,
                               env=dict(os.environ, SUBJECT=p, STRONG="strong", INCLUDE=os.path.join(d, "inc"), LINT_CACHE="off",
                                        EXCHANGE_ENDS="Sender", CLAIMS="claims"))
            check("one end: lint: " + name, r.returncode == code and expect in r.stdout + r.stderr,
                  "(exit %d) %s" % (r.returncode, (r.stdout + r.stderr)[-400:]))


SCOPE_CLAIMS = ("CLAIM( shadowed )\n{\n  for ( uint64_t a : all<uint64_t>( 0, 0 ) ) {\n    Key k( a, 0 );\n    uint64_t x = k.mix( 0 );\n"
                "    HOLDS( x == 1 );\n  }\n  for ( uint64_t x : all<uint64_t>() ) {\n    for ( uint64_t x3 : all<uint64_t>( 0, 0 ) ) {\n"
                "      HOLDS( x3 == 0 );\n      HOLDS( x < 1000 || x > 18446744073709550000ull );\n    }\n  }\n}\n\n"
                "CLAIM( leaked )\n{\n  for ( uint64_t a : all<uint64_t>( 1, 0 ) ) {\n    Key k( a, 0 );\n    HOLDS( k.mix( 0 ) == 1 );\n  }\n"
                "  for ( uint64_t x : all<uint64_t>() ) {\n    Key j( x, 0 );\n    HOLDS( x < 1000 || x > 18446744073709550000ull );\n  }\n}\n\n")


def claims_scope_cases():
    """The fresh review of 2026-12-15 (docs/reviews/2026-12-15-fresh-review-batch-g14-g16.md), 1 and 2: what a
    claim's later loop is owed, written as of its own names. Each claim is false in C++ at x = 5000, which run
    small does not try, and each was PROVED by the draft when (1) a name kept in an earlier loop was read, in a
    later one, as the Lean name it had been kept as (x3), and (2) an earlier loop's bounds were said of what
    followed it, on a name not bound there (a). Read only (READ_ONLY=claims), no Lean."""
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        replace("claims/Key.claims.cpp", "/* Whatever key it was", SCOPE_CLAIMS + "/* Whatever key it was")(work)
        r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Key"], capture_output=True, text=True,
                           env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="claims"))
        owed = open(os.path.join(work, "gen", "KeyClaimsOwed.lean")).read() if os.path.exists(os.path.join(work, "gen", "KeyClaimsOwed.lean")) else ""
        line = {n: next((l for l in owed.split("\n") if l.strip().startswith(n + " :")), "") for n in ("shadowed_loop3", "leaked_loop2")}
        check("claims: review 1: a later loop's x is x, not the name an earlier loop's kept x had",
              r.returncode == 0 and "(x < 1000#64)" in line["shadowed_loop3"] and "x3 < 1000" not in line["shadowed_loop3"], line["shadowed_loop3"] or r.stdout[-300:])
        check("claims: review 2: an earlier loop's bounds are not said of what follows it",
              r.returncode == 0 and "≤ a" not in line["leaked_loop2"] and "(x < 1000#64)" in line["leaked_loop2"], line["leaked_loop2"] or r.stdout[-300:])


# docs/QUEUE.md item 69 (play, 2026-12-17, docs/play/2026-12-17-fool-the-prover.md): a conversion in a claim,
# each claim false in C++ at a value run small does not try. Before the fix the claims reader stepped
# through a cast as through parentheses: `static_cast<uint8_t>( value ) != 77 || value < 1000` owed
# `value ≠ 77#32 ∨ value < 1000#32`, true, and was PROVED; false at 1101.
CONV_CLAIMS = """CLAIM( cast_static )
{
  for ( uint32_t value : all<uint32_t>() ) {
    HOLDS( static_cast<uint8_t>( value ) != 77 || value < 1000 );
  }
}

CLAIM( cast_functional )
{
  for ( uint32_t value : all<uint32_t>() ) {
    HOLDS( uint8_t( value ) != 77 || value < 1000 );
  }
}

CLAIM( literal_wider )
{
  for ( uint8_t v : all<uint8_t>() ) {
    HOLDS( v == 300 || v != 44 );
  }
}

CLAIM( cast_wider )
{
  for ( uint32_t value : all<uint32_t>() ) {
    HOLDS( static_cast<uint64_t>( value ) < 4294967296ull );
  }
}

CLAIM( cast_wider_same )
{
  for ( uint32_t value : all<uint32_t>() ) {
    HOLDS( static_cast<uint64_t>( value ) <= 4294967295ull );
  }
}

CLAIM( cast_bool )
{
  for ( uint32_t value : all<uint32_t>() ) {
    HOLDS( static_cast<bool>( value ) == 1 || value == 0 );
  }
}

"""
CONV_C = """CLAIM( cast_c )
{
  for ( uint32_t value : all<uint32_t>() ) {
    HOLDS( (uint8_t)value != 77 || value < 1000 );
  }
}

"""
CONV_REFUSED = [
    ("a loop's variable narrower than all<T>'s (an implicit narrowing as it is made)",
     "CLAIM( narrowed )\n{\n  for ( uint8_t v : all<uint32_t>( 1000, 1100 ) ) {\n    HOLDS( v != 0 );\n  }\n}\n\n",
     "C++ converts each value as the variable is made"),
    ("a loop's range made by a call under a comma, the first of two (item 69's review: read as 0 to 5)",
     "CLAIM( comma )\n{\n  for ( uint32_t x : ( all<uint32_t>( 0, 5 ), all<uint32_t>( 0, 9 ) ) ) {\n    HOLDS( x <= 5 );\n  }\n}\n\n",
     "written as itself"),
    ("a cast to a signed type",
     "CLAIM( signed_cast )\n{\n  for ( uint32_t value : all<uint32_t>() ) {\n    HOLDS( static_cast<int>( value ) >= 0 || value < 5 );\n  }\n}\n\n",
     "a conversion to a signed type")]


def claims_conversion_cases():
    """docs/QUEUE.md item 69: every conversion in a claim is read as C++ makes it, to its type's width, or
    refused. Each statement below is the one owed after the fix; before it, cast_static, cast_functional and
    literal_wider were each true of every value (cast_static was PROVED, false at 1101), cast_wider was false
    of every value (`value < 4294967296#32`), cast_bool said `value = 1#32`, cast_c was refused (a number
    not read), and the two refused here were read (the first as every v from 232 to 76, none, so anything
    held). cast_wider_same is a guard, the same before and after. Read only (READ_ONLY=claims), no Lean."""
    want = {"cast_static_loop1": "((((value).setWidth 8) ≠ 77#8) ∨ (value < 1000#32))",
            "cast_functional_loop1": "((((value).setWidth 8) ≠ 77#8) ∨ (value < 1000#32))",
            "literal_wider_loop1": "((((v).setWidth 16) = 300#16) ∨ (v ≠ 44#8))",
            "cast_wider_loop1": "(((value).setWidth 64) < 4294967296#64)",
            "cast_wider_same_loop1": "((value ≤ 4294967295#32) ∧ True)",
            "cast_bool_loop1": "(((if value = 0#32 then 0#8 else 1#8) = 1#8) ∨ (value = 0#32))"}
    c_style = {"cast_c_loop1": "((((value).setWidth 8) ≠ 77#8) ∨ (value < 1000#32))"}
    for name, claims, expect in [(None, CONV_CLAIMS, want), (None, CONV_C, c_style)] + CONV_REFUSED:
        with tempfile.TemporaryDirectory() as d:
            work = os.path.join(d, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            replace("claims/Key.claims.cpp", "/* Whatever key it was", claims + "/* Whatever key it was")(work)
            r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Key"], capture_output=True, text=True,
                               env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="claims"))
            if name is not None:
                check("claims: conversions: refused: " + name, r.returncode != 0 and expect in r.stdout + r.stderr,
                      "(exit %d) %s" % (r.returncode, (r.stdout + r.stderr).strip()[-300:]))
                continue
            owed = open(os.path.join(work, "gen", "KeyClaimsOwed.lean")).read() if os.path.exists(os.path.join(work, "gen", "KeyClaimsOwed.lean")) else ""
            for n, text in expect.items():
                line = next((l for l in owed.split("\n") if l.strip().startswith(n + " :")), "")
                check("claims: conversions: %s owes the conversion C++ makes" % n, r.returncode == 0 and text in line,
                      line or r.stdout[-300:])
    # The class reader, the same shape: text assigned from an index read through every cast to the iterator's
    # step, `+ static_cast<uint64_t>( static_cast<uint8_t>( n ) )` read as n (seen so on b56a470). Read only.
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        replace("sample/closed/tags.h", "last.assign( tag.begin() + 1, tag.end() );",
                "last.assign( tag.begin() + static_cast<uint64_t>( static_cast<uint8_t>( tag.size() + 255 ) ), tag.end() );")(work)
        r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Tags"], capture_output=True, text=True,
                           env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="1"))
        model = open(os.path.join(work, "gen", "TagsModel.lean")).read() if os.path.exists(os.path.join(work, "gen", "TagsModel.lean")) else ""
        line = next((l for l in model.split("\n") if "Prooc.dropFrom me.tag" in l), "")
        check("conversions: text from an index under two casts, each read (the class reader)",
              r.returncode == 0 and ".setWidth 8" in line, line or r.stdout[-300:])
    with tempfile.TemporaryDirectory() as d:     # (the review: `static_cast<uint32_t>( k )` was read as k)
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        replace("sample/closed/tags.h", "last.assign( tag.begin() + 1, tag.end() );",
                "last.assign( tag.begin() + static_cast<uint32_t>( tag.size() ), tag.end() );")(work)
        r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Tags"], capture_output=True, text=True,
                           env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="1"))
        check("conversions: text from an index narrowed to 32 bits: refused (the class reader)",
              r.returncode != 0 and "not an unsigned number of 64 bits" in r.stdout + r.stderr, (r.stdout + r.stderr)[-300:])


# The shake (docs/QUEUE.md item 69, to fit the owner's "any non-comment code parsed must move the tree, and a
# test shows the movement correct"): the cast's type changed, uint8_t to uint16_t, must move what is owed,
# and each statement must agree with the C++ at values in the middle of the range, not only at its ends.
# On b56a470 the two statements were byte for byte one (`value ≠ 77#32 ∨ value < 1000#32`): the cast moved nothing.
SHAKE_VALUES = [1101, 65613, 123456, 2147483725, 4294901837]     # low byte 77; low 16 bits 77; neither; ...


def claims_shake_cases():
    """Each statement evaluated by Lean (`decide`, core alone) at SHAKE_VALUES, against the C++ compiled and run at them."""
    owed = {}
    for t in ("uint8_t", "uint16_t"):
        claim = ("CLAIM( shaken )\n{\n  for ( uint32_t value : all<uint32_t>() ) {\n"
                 "    HOLDS( static_cast<%s>( value ) != 77 || value < 1000 );\n  }\n}\n\n" % t)
        with tempfile.TemporaryDirectory() as d:
            work = os.path.join(d, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            replace("claims/Key.claims.cpp", "/* Whatever key it was", claim + "/* Whatever key it was")(work)
            subprocess.run(["sh", os.path.join(work, "prove.sh"), "Key"], capture_output=True, text=True,
                           env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="claims"))
            path = os.path.join(work, "gen", "KeyClaimsOwed.lean")
            text = open(path).read() if os.path.exists(path) else ""
            owed[t] = next((l.strip() for l in text.split("\n") if l.strip().startswith("shaken_loop1 :")), "")
    check("claims: shake: the cast's type changed moves what is owed", owed["uint8_t"] and owed["uint16_t"] and owed["uint8_t"] != owed["uint16_t"],
          " / ".join(owed.values()))
    with tempfile.TemporaryDirectory() as d:
        cpp = os.path.join(d, "c.cpp")
        open(cpp, "w").write("#include <cstdint>\n#include <cstdio>\n#include <initializer_list>\nint main() {\n  for ( uint32_t value : { %s } ) {\n"
                             "    std::printf( \"%%d %%d\\n\", (int)( static_cast<uint8_t>( value ) != 77 || value < 1000 ),"
                             " (int)( static_cast<uint16_t>( value ) != 77 || value < 1000 ) );\n  }\n}\n"
                             % ", ".join("%du" % v for v in SHAKE_VALUES))
        built = subprocess.run(["c++", "-std=c++17", "-o", os.path.join(d, "c"), cpp], capture_output=True, text=True)
        ran = subprocess.run([os.path.join(d, "c")], capture_output=True, text=True).stdout.split() if built.returncode == 0 else []
        said = "∀ (value : BitVec 32), "
        lean = os.path.join(d, "e.lean")
        lines = []
        for t in ("uint8_t", "uint16_t"):
            body = owed[t][owed[t].index(said) + len(said):] if said in owed[t] else "False"
            lines += ["#eval decide (let value : BitVec 32 := %d#32; %s)" % (v, body) for v in SHAKE_VALUES]
        open(lean, "w").write("\n".join(lines) + "\n")
        r = subprocess.run([LEAN, lean], capture_output=True, text=True)
        got = r.stdout.split()
        n = len(SHAKE_VALUES)
        want = [("true" if x == "1" else "false") for x in ran[0::2] + ran[1::2]]
        check("claims: shake: each statement agrees with the C++ at the middle values (%s)" % ", ".join(map(str, SHAKE_VALUES)),
              len(ran) == 2 * n and got == want, "C++ %s, Lean %s %s" % (want, got, r.stderr[-200:]))


# The no-drop check (docs/QUEUE.md item 70, docs/PROPOSAL_tree-shake.md): every cursor the claims reader
# parses is consumed by a node of the tree it reads, or is a step that changes no value, else the claim is
# refused. Each case below plants one fault in a copy of claims_reader.py, a way to drop a node, and sees
# the check refuse at that node; each planted reader reads the claim without the check (seen red so,
# 2026-12-17). The step whose reason the fault breaks is named in the case.
STATIC_CAST = "    HOLDS( static_cast<uint8_t>( value ) != 77 || value < 1000 );\n"
# (Clang puts the narrowing inside the cast, as an implicit node of uint8_t; the cast itself is of its child's type)
NARROWED = "`value` is parsed but read into nothing owed (UNEXPOSED_EXPR, of type `uint8_t`)"
NO_DROP = [
    ("item 69's fix taken out (strip steps every cast and implicit node, as before d571fd4)",
     ("claims_reader.py", "if x is None or not (e.kind == K.PAREN_EXPR or (e.kind == K.UNEXPOSED_EXPR and bare(e.type) == bare(x.type))):",
      "if x is None or e.kind not in (K.UNEXPOSED_EXPR, K.PAREN_EXPR, K.CXX_FUNCTIONAL_CAST_EXPR, K.CXX_STATIC_CAST_EXPR):"),
     "Key", "CLAIM( dropped )\n{\n  for ( uint32_t value : all<uint32_t>() ) {\n" + STATIC_CAST + "  }\n}\n",
     NARROWED),
    ("same type: an implicit conversion of another type stepped (a 64-bit number handed as 32)",
     ("claims_reader.py", "if src.width == dst.width and (src.is_bool or not dst.is_bool):",
      "if e.kind == K.UNEXPOSED_EXPR or (src.width == dst.width and (src.is_bool or not dst.is_bool)):"),
     "Mark", "CLAIM( dropped )\n{\n  for ( uint64_t v : all<uint64_t>() ) {\n    Mark m( v );\n    HOLDS( m.at( 11 ) == ( v & 255 ) );\n  }\n}\n",
     "`v` is parsed but read into nothing owed (UNEXPOSED_EXPR"),
    ("same bits: a conversion into a bool stepped as one of the same width",
     ("claims_reader.py", "if src.width == dst.width and (src.is_bool or not dst.is_bool):", "if src.width == dst.width:"),
     "Key", "CLAIM( dropped )\n{\n  for ( uint8_t b : all<uint8_t>() ) {\n    HOLDS( static_cast<bool>( b ) == 1 || b == 0 );\n  }\n}\n",
     "`b` is parsed but read into nothing owed (UNEXPOSED_EXPR, of type `bool`)"),
    ("widened to compare: a narrowing under a comparison stepped",
     ("claims_reader.py", "while isinstance(n, Conv) and n.dst.width >= n.src.width and not n.dst.is_bool:",
      "while isinstance(n, Conv) and not n.dst.is_bool:"),
     "Key", "CLAIM( dropped )\n{\n  for ( uint32_t value : all<uint32_t>() ) {\n" + STATIC_CAST + "  }\n}\n",
     NARROWED),
    ("part of a type: a constructor's argument is not its type's",
     ("claims_reader.py", "if by and list(by[0].get_arguments()):", "if False:"),
     "Mark", "CLAIM( dropped )\n{\n  for ( uint32_t b : all<uint32_t>() ) {\n    Mark m( b );\n    HOLDS( m.at( 11 ) == ( b & 255 ) );\n  }\n}\n",
     "`b` is parsed but read into nothing owed (DECL_REF_EXPR"),
    # and one the reader as it stands dropped (seen read on 3554678 as a Mark made of nothing): made by a
    # conversion, `Mark m = b;`, whose constructor's call is not the declaration's child
    ("a Mark made by a conversion (`Mark m = b;`), not by its constructor's call", None,
     "Mark", "CLAIM( dropped )\n{\n  for ( uint32_t b : all<uint32_t>() ) {\n    Mark m = b;\n    HOLDS( m.at( 11 ) == ( b & 255 ) );\n  }\n}\n",
     "`b` is parsed but read into nothing owed (CALL_EXPR"),
    # The fresh review (Opus, 2026-12-17), each seen read on c0e8d0b: a cast to a reference reads the
    # object's bytes as another type, not its value converted (`(bool&) b` is 0 at 256, owed b ≠ 0)
    ("a cast to a reference, made a bool (the review, 1a)", None,
     "Key", "CLAIM( dropped )\n{\n  for ( uint32_t b : all<uint32_t>( 1, 300 ) ) {\n    HOLDS( (bool&) b );\n  }\n}\n",
     "a cast to a reference"),
    ("a cast to a reference, by a type that names one (the review, 1a)", None,
     "Key", "CLAIM( dropped )\n{\n  for ( uint32_t b : all<uint32_t>( 1, 300 ) ) {\n    HOLDS( std::add_lvalue_reference<bool>::type( b ) );\n  }\n}\n",
     "a cast to a reference"),
    ("a cast to a reference, wider, compared (the review, 1b)", None,
     "Key", "CLAIM( dropped )\n{\n  for ( uint32_t b : all<uint32_t>( 1, 300 ) ) {\n    HOLDS( (uint64_t&) b == b );\n  }\n}\n",
     "a cast to a reference"),
    # and an attribute before a declared name, which is not its type (`cleanup` runs a call at the scope's end)
    ("an attribute before an object's name (the review, 2)", None,
     "Mark", "CLAIM( dropped )\n{\n  for ( uint32_t b : all<uint32_t>( 0, 9 ) ) {\n    __attribute__(( cleanup( free ) )) Mark m( b );\n    HOLDS( m.at( 11 ) == b );\n  }\n}\n",
     "`__attribute__`, a keyword not on the list"),        # (since 2026-12-18 refused earlier: accepted.KEYWORDS)
    ("an attribute before a loop's variable (the review, 2)", None,
     "Mark", "CLAIM( dropped )\n{\n  for ( [[gnu::cleanup( free )]] uint32_t b : all<uint32_t>( 0, 9 ) ) {\n    Mark m( b );\n    HOLDS( m.at( 11 ) == b );\n  }\n}\n",
     "an attribute")]


def read_claims(name, claims, fault=None):
    """`claims` added to the end of claims/NAME.claims.cpp, in a copy of the prover with `fault` (a
    replacement) made, read only: (exit code, its output, gen/NAMEClaimsOwed.lean)."""
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        if fault is not None:
            replace(*fault)(work)
        with open(os.path.join(work, "claims", name + ".claims.cpp"), "a") as f:
            f.write("\n" + claims)
        r = subprocess.run(["sh", os.path.join(work, "prove.sh"), name], capture_output=True, text=True,
                           env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="claims"))
        path = os.path.join(work, "gen", name + "ClaimsOwed.lean")
        return r.returncode, r.stdout + r.stderr, open(path).read() if os.path.exists(path) else ""


def claims_no_drop_cases():
    """docs/QUEUE.md item 70: each planted way to drop a node is refused by the no-drop check, at the
    node; and a parenthesis that groups nothing leaves what is owed as it was. Read only, no Lean."""
    for name, fault, klass, claims, expect in NO_DROP:
        rc, out, _ = read_claims(klass, claims, fault)
        check("claims: no drop: refused: " + name, rc != 0 and expect in out, "(exit %d) %s" % (rc, out.strip()[-300:]))
    rc, _, owed = read_claims("Key", "CLAIM( grouped )\n{\n  for ( uint32_t value : all<uint32_t>() ) {\n    HOLDS( ( value ) < 1000 );\n  }\n}\n\n"
                                     "CLAIM( bare )\n{\n  for ( uint32_t value : all<uint32_t>() ) {\n    HOLDS( value < 1000 );\n  }\n}\n")
    said = {n: next((l.strip()[len(n):] for l in owed.split("\n") if l.strip().startswith(n + " :")), None) for n in ("grouped_loop1", "bare_loop1")}
    check("claims: no drop: a parenthesis that groups nothing leaves what is owed as it was",
          rc == 0 and said["grouped_loop1"] is not None and said["grouped_loop1"] == said["bare_loop1"], str(said))


# A class whose method takes a window, and a type made from each sequence of every_bytes() whose data()
# is an array of its own (decayed to a pointer where the window is made): docs/QUEUE.md item 71.
WINDOW_HPP = """#pragma once
#include <cstdint>
#include "%s"
template <typename V> struct Foo {
  unsigned char a[4] = { 0, 0, 0, 0 };
  Foo( const V& ) {}
  unsigned char ( &data() )[4] { return a; }
  uint64_t size() const { return 4; }
};
class W {
public:
  W() noexcept : n( 0 ) {}
  uint64_t first( Strong::subarray<const unsigned char*> d ) const noexcept { if ( d.size() == 0 ) { return 1; } return 0; }
  bool invariant() const { return true; }
private:
  uint64_t n;
};
"""
WINDOW_CLAIM = """#include <cstdint>
#include <vector>
#include "W.hpp"
#include "forall.h"
CLAIM( c )
{
  for ( %s b : every_bytes() ) {
    W w;
    HOLDS( w.first( Strong::subarray<const unsigned char*>( b.data(), b.size() ) ) == 1 || b.size() != 0 );
  }
}
"""
BYTE_VECTOR = ("claims_reader.py", "        seq = byte_vector(var.type)\n        if not seq and",
               "        seq = \"vector<unsigned char\" in var.type.get_canonical().spelling\n        if False and")


def read_window_claim(seq, faults=()):
    """W.claims.cpp of a loop over `seq` read against W (WINDOW_HPP), by a copy of the prover with each
    fault made; read only, no Lean: (exit code, output)."""
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        for f in faults:
            replace(*f)(work)
        open(os.path.join(d, "W.hpp"), "w").write(WINDOW_HPP % os.path.join(work, "trusted", "subarray.h"))
        open(os.path.join(d, "W.claims.cpp"), "w").write(WINDOW_CLAIM % seq)
        out = ""
        for step in [[sys.executable, os.path.join(work, "prooc.py"), os.path.join(d, "W.hpp"), "--class", "W", "-o", "gen"],
                     [sys.executable, os.path.join(work, "claims.py"), os.path.join(d, "W.claims.cpp"), "--class", "W", "--named", "W",
                      "--file", "W=" + os.path.join(d, "W.hpp"), "-I" + d, "-I" + os.path.join(work, "model"), "-o", "gen"]]:
            r = subprocess.run(step, capture_output=True, text=True, cwd=d)
            out = r.stdout + r.stderr
            if r.returncode != 0:
                break
        return r.returncode, out


def claims_window_cases():
    """docs/QUEUE.md item 71, and the owner's answer to question 1 of docs/PROPOSAL_tree-shake.md ("no
    general pointer cast"): a window's argument steps a pointer conversion only to the same pointee,
    `const` aside (claims_reader.same_pointee), and a loop's sequence of bytes is std::vector<unsigned
    char> by its declaration (claims_reader.byte_vector). Each seen read on 8affdf0 (the window
    `W( b.data(), b.size() )` of Foo's own four bytes owed as every Bytes). Read only, no Lean."""
    rc, out = read_window_claim("const std::vector<unsigned char>&")
    check("claims: window: a sequence's bytes, `const` added where the window is made, read", rc == 0, out.strip()[-300:])
    rc, out = read_window_claim("Foo<std::vector<unsigned char>>")
    check("claims: window: a type made from each sequence is not the sequence (byte_vector)",
          rc != 0 and "a sequence of bytes is a std::vector<unsigned char>" in out, "(exit %d) %s" % (rc, out.strip()[-300:]))
    rc, out = read_window_claim("Foo<std::vector<unsigned char>>", [BYTE_VECTOR])
    check("claims: window: an array decayed to a pointer is no step (same_pointee; byte_vector taken out)",
          rc != 0 and "`b . data ( )` is parsed but read into nothing owed (UNEXPOSED_EXPR" in out, "(exit %d) %s" % (rc, out.strip()[-300:]))
    # Not reachable in a claim (same_pointee's docstring says why): a pointer to a base, and to void*.
    # Planted in plain C++, each conversion is seen not stepped by window(), and the one that adds
    # `const` alone stepped.
    import clang.cindex as ci
    from claims_reader import ProofReader, key
    text = ("struct B {}; struct D : B {};\n"
            "struct ToBase { ToBase( const B* p ) {} }; struct ToVoid { ToVoid( const void* p ) {} };\n"
            "struct ToConst { ToConst( const unsigned char* p ) {} };\n"
            "void f( D* d, unsigned char* u ) { ToBase x( d ); ToVoid y( u ); ToConst z( u ); }\n")
    tu = ci.Index.create().parse("planted.cpp", args=["-x", "c++", "-std=c++20"], unsaved_files=[("planted.cpp", text)])
    calls = [c for c in tu.cursor.walk_preorder() if c.kind == ci.CursorKind.CALL_EXPR and c.referenced is not None
             and c.referenced.kind == ci.CursorKind.CONSTRUCTOR and c.location.line == 4]
    check("claims: window: planted, three constructors' calls found", sorted(c.spelling for c in calls) == ["ToBase", "ToConst", "ToVoid"],
          str([c.spelling for c in calls]))
    for c in calls:
        conv = [x for x in c.walk_preorder() if x.kind == ci.CursorKind.UNEXPOSED_EXPR and x.type.get_canonical().kind == ci.TypeKind.POINTER
                and len(list(x.get_children())) == 1 and list(x.get_children())[0].type.get_canonical().spelling != x.type.get_canonical().spelling]
        stepped = {key(x) for x in ProofReader.window(c)}
        want = c.spelling == "ToConst"
        check("claims: window: planted, %s's pointer conversion %s" % (c.spelling, "stepped" if want else "not stepped"),
              len(conv) == 1 and (key(conv[0]) in stepped) == want, "%d conversions, %s" % (len(conv), [x.type.spelling for x in conv]))


# docs/QUEUE.md item 71: the class reader's no-drop check (reader.no_drop). Each case is a sample edited
# to write a cast or an operand the reader must read, and a fault planted in reader.py that drops it, as
# the reader did before item 69 (the first three: the proposal's "possibly the same hole" sites, by what
# they read; the last two, two other ways to drop). Each is seen read with the fault and the check taken
# out (the drop, unseen), refused with the fault and the check, and as `now` says with neither.
NO_CHECK = ("reader.py", "    used = {cursor_key(c) for c in also}\n", "    return\n")
DROPPED = "is parsed but read into nothing in the model"
READER_DROPS = [
    ("the index of text from a string: a narrowing cast in it", "Tags",
     ("sample/closed/tags.h", "last.assign( tag.begin() + 1, tag.end() );",
      "last.assign( tag.begin() + static_cast<uint64_t>( static_cast<uint8_t>( tag.size() ) ), tag.end() );"),
     [("reader.py", "            inner, stepped = n, []\n            while inner.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR) and len(list(inner.get_children())) == 1 \\\n"
                    "                    and (inner.kind == CK.PAREN_EXPR or inner.type.get_canonical().kind in SIGNED):\n"
                    "                stepped.append(inner)\n                inner = list(inner.get_children())[0]\n",
       "            inner, stepped = unparen(n), []\n            while inner.kind in (CK.UNEXPOSED_EXPR, CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR) and \\\n"
       "                    len([y for y in inner.get_children() if y.kind != CK.TYPE_REF]) == 1:\n"
       "                inner = [y for y in inner.get_children() if y.kind != CK.TYPE_REF][0]\n")],
     DROPPED, "read"),
    ("a method that gives a field's bytes: a pointer cast to another pointee", "Mark",
     ("sample/made/mark.h", "{ return bytes; }", "{ return reinterpret_cast<const unsigned char*>( reinterpret_cast<const char*>( bytes ) ); }"),
     [("reader.py", "    f = value[0] if len(value) == 1 else None\n", "    f = unparen(value[0]) if len(value) == 1 else None\n"),
      ("reader.py", "    while f is not None and only_child(f) is not None and (decays(f) or step(f, []) is not None):\n"
                    "        decayed += [f] if decays(f) else []\n        f = only_child(f)\n",
       "    while f is not None and f.kind in (CK.UNEXPOSED_EXPR, CK.CSTYLE_CAST_EXPR, CK.CXX_REINTERPRET_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR) \\\n"
       "            and len([x for x in f.get_children() if x.kind != CK.TYPE_REF]) == 1 \\\n"
       "            and [x for x in f.get_children() if x.kind != CK.TYPE_REF][0].type.get_canonical().kind in (TK.POINTER, TK.CONSTANTARRAY):\n"
       "        f = unparen([x for x in f.get_children() if x.kind != CK.TYPE_REF][0])\n")],
     DROPPED, "refused"),
    ("a number: a static_cast read as what it casts", "Latch",
     ("sample/made/latch.h", "    seen[at] = 1;\n    count++;", "    seen[at] = 1;\n    count = count + static_cast<uint8_t>( at );"),
     [("reader.py", "            e = self.expr(inner[0])\n            return Conv(",
       "            if k == CK.CXX_STATIC_CAST_EXPR:\n                return self.expr(unparen(inner[0]))\n            e = self.expr(inner[0])\n            return Conv(")],
     DROPPED, "read"),
    ("a condition: the right side of && left out", "Latch",
     ("sample/made/latch.h", "    if ( at >= 16 ) {", "    if ( at >= 16 || at == 3 ) {"),
     [("reader.py", "                x = self.cond(a)\n                return Logic(op, x, self.cond(b), place=at)",
       "                x = self.cond(a)\n                return x")],
     DROPPED, "read"),
]


# The fresh review of item 71 (Opus, 2026-12-18): each read on 8f4639c, the C++ other than the model
# (g++: the process goes on, count 1001, a segfault, a read past a string, count 0 after 16), refused now.
REVIEWED_71 = [
    ("1: a statement that begins `assert` and is more: what follows the assert (refused as every assert is since QUEUE 103)", "Latch",
     ("sample/made/latch.h", "    if ( at >= 16 ) {\n      abort();\n    }", "    assert( at < 16 ), count = 1000;"), "an assert (<cassert>'s macro)"),
    ("1: a statement that begins with the letters `assert`: a name", "Latch",
     ("sample/made/latch.h", "    uint32_t i = at % 16;", "    uint32_t asserted = 0;\n    asserted = at < 16 ? 5u : 7u;\n"
                                                         "    count = count + asserted;\n    uint32_t i = at % 16;"), "conditional operator"),
    ("2: a system call before an end, its argument a cast of a literal", "Latch",
     ("sample/made/latch.h", "    if ( at >= 16 ) {\n      abort();\n    }", "    if ( at >= 16 ) { getenv( (const char*) 16 ); exit( 1 ); }"), "call expr"),     # (of latch.h's own <cstdlib>: until 2026-12-19 fputs and stderr, which latch.h does not compile with where it stands, now paired: QUEUE 128)
    ("2: a thrown value made of a subscript of a literal", "Mark",
     ("sample/made/mark.h", 'throw std::length_error( "a mark is made of 8 bytes" );',
      'throw std::length_error( &"a mark is made of 8 bytes"[ 4000 ] );'), "a thrown value made of more than literals"),
    ("3: a bit-field", "Latch", ("sample/made/latch.h", "  uint32_t count;", "  uint32_t count : 4;"), "a bit-field"),
    ("3: a field's default initializer", "Latch", ("sample/made/latch.h", "  uint32_t count;", "  uint32_t count = 1;"),
     "a field with a default initializer"),
]


# The Fable review of 2026-12-18: the cases read alone (no Lean), FABLE above.
FABLE_READS = [
    ("3 (t8): a #if after a comment on its line, in a claims file", "Box", "t8", "claims", 1, "`#if`: a directive not on the list"),
    # (since 2026-12-18 each of the next ones refused earlier, by the lists of accepted.py)
    # (since QUEUE 99, refused earlier, by the conditional's name no file defines: compiler_chosen finds the
    # directive by the same directive_marks, so the line after a comment is still seen)
    ("3 (t9): a #if after a comment on its line, in the class", "Box", "t9", "1", 2,
     "box.h:11: `#if`: a directive not on the list"),
    ("3, planted: a %:ifdef (the digraph) after a comment on its line, in the class", "Gate", "p91", "1", 2,
     "gate.h:14: a directive by `%:`"),
    ("5 (reader-7): a memset of a bool array with 2", "Flags", "reader-7", "1", 2, "a memset of an array of bool with the byte 2"),
    ("5, planted: a memset of part of a bool array with 7", "Bits", "p93", "1", 2, "the bytes of an array of bool"),
    ("7 (reader-10): a throw of runtime_error under THROWS( std::logic_error )", "N2", "reader-10", "1", 2,
     "a throw of `std::runtime_error`, which is not what THROWS( std::logic_error ) lists"),
    ("7, planted: a call of a method that throws runtime_error, under THROWS( std::logic_error )", "N3", "p95", "1", 2,
     "a call of 'check', which may throw `std::runtime_error`"),
    # (the fresh review of QUEUE items 89 to 95, 2026-12-18: constructs 3 and 6, each read on 95a4d44)
    ("review 3 (c3-trigraph): a trigraph in a class's comment, `??/` and `??=define`", "Gate", "c3", "1", 2, "a trigraph"),
    ("review 3, planted: a trigraph ending a line comment in a claims file", "Box", "p3", "claims", 1, "a trigraph"),
    ("review 6 (c6-throws): THROWS in a comment before the THROWS", "N4", "c6", "1", 2,
     "a throw of `std::runtime_error`, which is not what THROWS( std::logic_error ) lists"),
    ("review 6, planted: THROWS in a line comment before the THROWS", "N6", "p6", "1", 2,
     "a throw of `std::runtime_error`, which is not what THROWS( std::logic_error ) lists"),
    ("review 6 (c6-alias): THROWS( Err ), Err a member alias of runtime_error, ::Err thrown", "N5", "c6a", "1", 2,
     "`Err` is not found as one class defined in the text read"),
    ("review 6, planted: THROWS( Fault ), Fault a member typedef, ::Fault thrown", "N7", "p6a", "1", 2,
     "`Fault` is not found as one class defined in the text read"),
]


# The Fable review of 2c30391 (QUEUE items 98, 99, 101, 102), read alone (no Lean): each review case was read
# on bc29f3c (and PROVED there with the review's proofs, docs/reviews/2026-12-18-fable-soundness-2.md), and is
# refused now; and one planted beside each, of the same class. (what, classes, case, READ_ONLY, exit, expected)
FABLE2_READS = [
    ("2 (laws-7): a member of a class template specialized for one instance after it, in its file", "kept_of", "laws-7", "1", 2,
     "a specialization of `kept_of`, a template of the set or of the prover's own (its member `least`)"),
    ("2, planted: a member specialized in a header the class's file includes", "kept_of", "p98", "1", 2,
     "a specialization of `kept_of`, a template of the set or of the prover's own (its member `number`)"),
    ("3 (cxx-1): a class of model/ whose field's type is chosen by #ifdef __clang__", "Wide", "cxx-1", "1", 2,
     "`__clang__`, a name reserved"),     # (since 2026-12-18 refused earlier, here and below: accepted.py)
    ("3 (cxx-2): the same class read where it stands, its `needs` name chosen by #ifdef __clang__", "Wide", "cxx-2", "1", 2,
     "`__clang__`, a name reserved"),
    ("3 (cxx-4): a constant of a class of model/ that is __GNUC__", "Gate", "cxx-4", "1", 2, "`__GNUC__`, a name reserved"),
    ("3, planted: a `needs` name chosen by a flag (#ifdef SMALL_WORDS) in a header the class's file includes", "Wide", "p99", "1", 2,
     "#ifdef tests SMALL_WORDS, which no file of the program read here defines"),
    ("note (fc-noexc): a noexcept method that says pre, which failed the comparison's compile", "Desk", "fc-noexc", "1", 2,
     "'receive' says noexcept and pre( ... )"),
    ("note, planted: a noexcept constructor that says pre", "kept_of", "p102b", "1", 2, "'kept_of' says noexcept and pre( ... )"),
    ("5 (laws-4): `==` of two T in a claim of every instance, false at a floating T's NaN", "kept_of", "laws-4", "claims", 1,
     "in a claim of every instance, `==`"),
    ("5, planted: `!=` of two T in a claim of every instance", "kept_of", "p101", "claims", 1, "in a claim of every instance, `!=`"),
    # The fresh review of QUEUE 97 to 102 (2026-12-18): each PROVED on the fixes before it, false as g++ builds it.
    ("review F3 (r-f3): an #include whose name is made of __GNUC__", "Ring", "r-f3", "1", 2, "`#include` not in its listed form"),
    ("review F4 (r-f4): `#ifndef W / #define W 1`, then #if W, which -DW=0 overrides", "Shelf2", "r-f4", "1", 2,
     "shelf2.h:7: `#if`: a directive not on the list"),
    ("review F4, planted: the same default written `#if !defined( W )`", "Tally", "p-f4", "1", 2,
     "tally.h:5: `#if`: a directive not on the list"),
    ("review F6 (r-f6): a method declared `(pre)`, erased where called by the prover's -Dpre(x)=", "Odd", "r-f6", "1", 2,
     "a declaration named pre"),
    ("review F6, planted: a field named post", "Posted", "p-f6", "1", 2, "a declaration named post"),
    ("review F7 (r-f7): `uses Pct`, whose from/ file says `class Safe`", "Pct Meter2", "r-f7", "1", 1,
     "it uses Pct, whose from/ file names the class Safe"),
    ("review F8 (r-f8): `>=` of two T in a claim of every instance, a T's own and not `<=` turned round", "bounded_of", "r-f8",
     "claims", 1, "in a claim of every instance, `>=`"),
    # QUEUE 103, F5 (the owner, 2026-12-18: "5. ok."): each PROVED on 1969225, and -DNDEBUG compiles its assert away.
    ("review F5 (r-f5): Latch's assert, a class read where it stands", "Latch", "r-f5", "1", 2, "an assert (<cassert>'s macro)"),
    ("review F5, planted (p103-f5): an assert in a class of model/", "Slots", "p103-f5", "1", 2, "an assert (<cassert>'s macro)"),
]


def fable2_reads():
    """QUEUE items 98, 99, 101 and 102 (FABLE2_READS): each refused now, before Lean."""
    for what, klass, case, ro, code, expect in FABLE2_READS:
        got, out = prove(with_env(fable(case), READ_ONLY=ro), klass)
        check("fable2 %s: refused" % what, got == code and expect in out, "(exit %d) %s" % (got, out.strip()[-300:]))
    # Finding 7: the widths read are Clang's target's; a CXX for another target (c++ -m32: a long of 4 bytes) is refused.
    with tempfile.TemporaryDirectory() as d:
        cxx = os.path.join(d, "cxx-m32")
        open(cxx, "w").write('#!/bin/sh\nexec c++ -m32 "$@"\n')
        os.chmod(cxx, 0o755)
        got, out = prove(with_env(lambda work: None, READ_ONLY="1", CXX=cxx), "Gauge")
        check("fable2 7: a CXX of another target (c++ -m32): refused", got == 1 and "differ on the target" in out
              and "__SIZEOF_LONG__" in out, "(exit %d) %s" % (got, out.strip()[-300:]))


def keyed_reads():
    """testkeys.py (QUEUE item 96): what a case reads is seen through every program it starts and
    every copy it makes, and a change to any of it changes the key; what it only copied, or made, is
    not an input. Seen red: a scratch commit (never merged) that kept a copy's reads as its own path's."""
    if shutil.which("strace") is None:
        print("keyed reads: no strace here, so no case is keyed: not run")
        return
    with tempfile.TemporaryDirectory() as d:
        d = os.path.realpath(d)
        src, scratch = os.path.join(d, "src"), os.path.join(d, "scratch")
        os.makedirs(os.path.join(src, "sub"))
        os.makedirs(scratch)
        for f, text in (("a.txt", "a"), ("b.txt", "b"), ("c.txt", "c"), ("sub/x", "x"), ("m.py", "M = 1\n")):
            open(os.path.join(src, f), "w").write(text)
        prog = ("import shutil, subprocess, sys\n"
                "shutil.copytree(%r, %r)\n"                      # b.txt read only in the copy, c.txt not at all
                "open(%r).read()\n"
                "open(%r, 'w').write('made')\nopen(%r).read()\n"  # what it made: not an input
                "subprocess.run(['sh', '-c', 'cat a.txt > /dev/null; [ -f none ] || ls sub > /dev/null'], cwd=%r, check=True)\n"
                "sys.path.insert(0, %r)\nimport m\n") % (src, os.path.join(scratch, "w"), os.path.join(scratch, "w", "b.txt"),
                                                          os.path.join(scratch, "made"), os.path.join(scratch, "made"), src, src)
        def run():
            shutil.rmtree(os.path.join(scratch, "w"), ignore_errors=True)
            log = os.path.join(d, "trace")
            subprocess.run(testkeys.traced([sys.executable, "-c", prog], log), check=True, env=dict(os.environ, PYTHONDONTWRITEBYTECODE=""))
            return testkeys.inputs(testkeys.reads(log, os.getcwd()), scratch)
        run()       # (m's .pyc made)
        ins = run()
        at = lambda f: os.path.join(src, f)
        check("keyed reads: a file read by a program it starts", ins.get(at("a.txt")) == "read", repr(ins.get(at("a.txt"))))
        check("keyed reads: a file read in a copy it made is read where it was copied from", ins.get(at("b.txt")) == "read", repr(ins.get(at("b.txt"))))
        check("keyed reads: a file it copied and never read is not read", ins.get(at("c.txt")) != "read", repr(ins.get(at("c.txt"))))
        check("keyed reads: what it made is not an input", not [p for p in ins if p.startswith(scratch)], repr([p for p in ins if p.startswith(scratch)][:3]))
        check("keyed reads: a path looked up and not there", ins.get(at("none")) == "absent", repr(ins.get(at("none"))))
        check("keyed reads: a directory listed", ins.get(at("sub")) == "list", repr(ins.get(at("sub"))))
        check("keyed reads: a module imported from its .pyc is its .py, read", ins.get(at("m.py")) == "read", repr(ins.get(at("m.py"))))
        def same():
            return all(testkeys.state(p, k, {}) == was[p] for p, k in ins.items())
        was = {p: testkeys.state(p, k, {}) for p, k in ins.items()}
        for name, f, text in (("a file copied and not read", "c.txt", "cc"),):
            open(at(f), "w").write(text)
            check("keyed reads: the key the same when %s changes" % name, same())
        for name, f, text in (("a file read", "a.txt", "aa"), ("a file read in a copy", "b.txt", "bb"), ("a module", "m.py", "M = 22\n"),
                              ("a file looked up and not there", "none", ""), ("a directory listed", "sub/y", "")):
            was = {p: testkeys.state(p, k, {}) for p, k in ins.items()}     # (each change seen alone)
            old = open(at(f)).read() if os.path.exists(at(f)) else None
            open(at(f), "w").write(text)
            check("keyed reads: the key changes when %s changes" % name, not same())
            if old is None:
                os.remove(at(f))
            else:
                open(at(f), "w").write(old)


keyed_reads.untraced = True      # (it runs strace, which cannot run under the strace a keyed case runs under: never keyed)


def domains_agree():
    """domains.py (the tools' reading of which names are one domain) says what prove.sh's domain_of says,
    of every name with a from/ file: prove.sh's own awk line is run, so the two cannot part unseen. And
    what the tools ask of it, on the prover's own names and on a directory made for it. No Lean."""
    import domains
    text = open(os.path.join(HERE, "prove.sh")).read()
    m = re.search(r"^domain_of\(\) \{\n.*\n    awk '([^'\n]*)' \"from/\$1\"\n\}$", text, re.M)
    check("domains: prove.sh's domain_of is one awk line of from/NAME", m is not None)
    here = os.getcwd()
    os.chdir(HERE)
    try:
        differ = []
        for n in sorted(os.listdir("from")) if m else []:
            sh = subprocess.run(["awk", m.group(1), os.path.join("from", n)], capture_output=True, text=True).stdout.strip()
            if sh != domains.namespace_of(n):
                differ.append("%s: prove.sh %r, domains.py %r" % (n, sh, domains.namespace_of(n)))
        check("domains: of each of from/'s %d names, domains.py's namespace is prove.sh's domain_of" % len(os.listdir("from")), not differ, "; ".join(differ[:5]))

        def ask(*words, stdin=""):
            r = subprocess.run([sys.executable, os.path.join(HERE, "domains.py")] + list(words), input=stdin, capture_output=True, text=True,
                               env={k: v for k, v in os.environ.items() if k != "NAMES"})
            return r.returncode, r.stdout.strip()
        for what, words, stdin, want in (
                ("an exchange is of its ends' domain", ["members", "Post"], "", (0, "Head Sender Receiver Sender_Receiver")),
                ("`::imp` is inside its domain", ["members", "Measure"], "", (0, "imp_greater greater")),
                ("a name in no namespace is a domain of one, by its own name", ["members", "Gauge"], "", (0, "Gauge")),
                ("to prove a domain: its members, and before them what they use", ["run", "Measure"], "", (0, "Bounds imp_greater greater")),
                ("who uses a domain", ["users", "Jars"], "", (0, "pour")),
                ("the domains a change touched: a from/ file, a sample's header, a proof; what is no domain's is not named",
                 ["touched"], "prover/from/Jar\nprover/sample/exchange/head.h\nprover/proofs/GaugeProof.lean\ndocs/QUEUE.md\n", (0, "Gauge Jars Post")),
                ("a change to the prover's own text reaches every domain: said by a line `*`", ["touched"], "prover/reader.py\n", (0, "*"))):
            got = ask(*words, stdin=stdin)
            check("domains: %s (%s)" % (what, " ".join(words)), got == want, repr(got))
        got = ask("members", "Jar")
        check("domains: a member's name is no domain: refused, saying which are (members Jar)", got[0] == 2 and "Jar: no domain: the domains are:" in got[1], repr(got))
        # (a directory of its own: what the prover's own names do not show; the independent review of 2026-12-30, 3)
        with tempfile.TemporaryDirectory() as d:
            for sub in ("from", "claims", "gen"):
                os.mkdir(os.path.join(d, sub))
            for name, text in (("from/A", "a.h\n"), ("from/B", "b.h\n"), ("claims/B.claims.cpp", ""), ("gen/BClaims.uses", "AModel\n"),
                               ("from/C", "c.h\nuses A B\n"), ("from/Jars", "j.h\n"), ("from/Jar", "j.h class Jars::Jar\n")):
                open(os.path.join(d, name), "w").write(text)

            def there(names, *words):
                r = subprocess.run([sys.executable, os.path.join(HERE, "domains.py")] + list(words), capture_output=True, text=True, cwd=d, env=dict(os.environ, NAMES=names))
                return r.returncode, r.stdout.strip()
            got = there("A B C", "users", "A")
            check("domains: a claims file is a user too (gen/BClaims.uses names A), and `uses A B` is two uses (users A)", got == (0, "B C"), repr(got))
            got = there("Jars Jar", "list")
            check("domains: a name in no namespace called as a namespace of other names is: refused, two domains with one word",
                  got[0] == 2 and "Jars: a name in no namespace, and a namespace of other names" in got[1], repr(got))
    finally:
        os.chdir(here)


def read_alone_by_laws():
    """A reading alone (READ_ONLY), with no gen/ of before, reads a class that uses another domain as its proofs
    do: through that domain's laws, as its from/ file says and nothing else does (prove.sh's by_laws). Until
    2026-12-31 that was decided by the file gen/ULaws.lean too, which a reading never writes: with gen/ gone
    (tools/check.sh --consumers removes it, and so a consumer's read-only script) Bay was read as if it saw Keg by
    its model, `structure Bay where keg : Keg`, said READ, and a consumer "read as it was" by that text. So a
    change to how a class seen through laws is read could not show there (the second review, R6): the generator
    made to apply a part's states in the container's order (the first review's O1) now does, in Vault's text.
    (Seen red, 2026-12-31: by_laws made to ask for the file; both checks fail.) No Lean."""
    names = ["Keg", "Water", "Bay", "Aisle", "Cellar", "Vault"]
    texts = ("Bay.tree", "BayModel.lean", "BayClaimsOwed.lean", "Aisle.tree", "AisleModel.lean", "CellarModel.lean", "VaultModel.lean")

    def read(edit):
        with tempfile.TemporaryDirectory() as d:
            work = os.path.join(d, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            edit(work)
            r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + names, capture_output=True, text=True,
                               env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="claims"))
            differ = [f for f in texts if not os.path.exists(os.path.join(work, "gen", f))
                      or open(os.path.join(work, "gen", f)).read() != open(os.path.join(HERE, "gen", f)).read()]
            return r.returncode, differ, (r.stdout + r.stderr).strip()[-300:]
    code, differ, said = read(lambda work: None)
    check("a reading alone, with no gen/ of before, reads Bay, Aisle, Cellar and Vault through the laws of what they use: the text their proofs are of (gen/, as committed)",
          code == 0 and differ == [], "(exit %d, differ: %s) %s" % (code, differ, said))
    code, differ, said = read(part_order_dropped)
    check("a reading alone, with no gen/ of before, of a prover that applies a part's states in the container's order: Vault's text differs (the lane of consumers sees it)",
          code == 0 and differ == ["VaultModel.lean"], "(exit %d, differ: %s) %s" % (code, differ, said))


def frames_claims_over_laws():
    """exchange_claims.py --frames of two ends that see a domain through its laws: refused, saying so (not yet; docs/QUEUE.md
    item 161). prove.sh does not reach it, as exchange.py refuses first (a red case of Asker_Teller): asked directly."""
    with tempfile.TemporaryDirectory() as d:
        for m in ("Asker.tree", "Teller.tree", "Bay.tree", "Keg.tree"):
            shutil.copy(os.path.join(HERE, "gen", m), d)
        r = subprocess.run([sys.executable, os.path.join(HERE, "exchange_claims.py"), os.path.join(HERE, "claims", "Asker_Teller.claims.cpp"),
                            "--ends", "Asker", "Teller", "--frames",
                            "--file", "Asker=" + os.path.join(HERE, "sample", "lent", "asker.h"), "--file", "Teller=" + os.path.join(HERE, "sample", "lent", "teller.h"),
                            "--named", "Asker=Stock::Asker", "--named", "Teller=Stock::Teller",
                            "-I" + os.path.join(HERE, "model"), "-I" + os.path.join(HERE, "sample"), "-o", d], capture_output=True, text=True)
        check("exchange claims: --frames of ends that see Keg through its laws: refused, saying so, and nothing written",
              r.returncode != 0 and "exchange claims: REFUSED: an end over Strong::Frames that sees Keg through its laws (not yet)" in r.stderr
              and not os.path.exists(os.path.join(d, "Asker_TellerClaimsOwed.lean")), "(exit %d) %s" % (r.returncode, r.stderr.strip()[-300:]))


def check_names_a_unit():
    """tools/check.sh takes a domain as its unit: with no word it refuses to start (until 2026-12-30 it was the
    whole check, and a second repository's proofs), the whole is asked for by name, and a word that is no
    domain is refused with the list. No Lean: each is refused before anything runs."""
    sh = os.path.join(HERE, "..", "tools", "check.sh")
    if not os.path.isfile(sh):      # (a copy of prover/ alone, as a consumer keeps: the tool is not there to hold)
        check("check.sh: not beside this prover (a copy of prover/ alone): nothing to hold", True)
        return

    def ask(*words):
        r = subprocess.run(["sh", sh] + list(words), capture_output=True, text=True, env=dict(os.environ, PYTHON=sys.executable, LEAN=LEAN))
        return r.returncode, (r.stdout + r.stderr).strip()
    got = ask()
    check("check.sh: with no word: refused, a domain or the whole is named",
          got == (2, "check: cannot start: name a domain (tools/check.sh DOMAIN...; tools/check.sh --domains lists them), or ask for the whole by name (tools/check.sh --whole)"), repr(got))
    got = ask("--whole", "Jars")
    check("check.sh: --whole with a domain: refused", got[0] == 2 and "--whole takes no domain" in got[1], repr(got))
    got = ask("Jar")
    check("check.sh: a member's name is no domain: refused, with the domains", got[0] == 2 and "Jar: no domain: the domains are:" in got[1] and " Jars " in got[1], repr(got))
    got = ask("--lite", "Jars")
    check("check.sh: a domain after another mode's word: refused", got[0] == 2 and "a domain is named alone" in got[1], repr(got))
    got = ask("--domains")
    check("check.sh --domains: each domain and its members", got[0] == 0 and "Jars: fits Jar" in got[1].split("\n") and "Gauge: Gauge" in got[1].split("\n"), repr(got)[:300])


def judge_order():
    """prove_many.py (the judge, side by side): a class waits for each class whose Lean it imports or
    that it uses, and for every class before it where an import is of none it knows."""
    import prove_many
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "__pycache__"))
        here = os.getcwd()
        os.chdir(work)
        try:
            order = ["Gauge", "Tally", "Water", "Tray", "Station", "Bounds", "larger"]
            got = prove_many.deps("Station", order)
            check("judge order: Station waits for Water and Tray, which it uses and imports, and no other", got == {"Water", "Tray"}, repr(got))
            check("judge order: Tally waits for none", prove_many.deps("Tally", order) == set(), repr(prove_many.deps("Tally", order)))
            p = os.path.join("proofs", "StationProof.lean")
            open(p, "w").write("import GaugeModel\n" + open(p).read())
            got = prove_many.deps("Station", order)
            check("judge order: an import of another class's module makes Station wait for it", got == {"Water", "Tray", "Gauge"}, repr(got))
            open(p, "w").write("import SomewhereModel\n" + open(p).read())
            got = prove_many.deps("Station", order)
            check("judge order: an import of no class known makes Station wait for every class before it", got == set(order[:4]), repr(got))
            open(p, "w").write("import largerModel\n" + open(p).read())
            got = prove_many.deps("Station", order)
            check("judge order: an import of a class after it makes Station wait for every class before it", got == set(order[:4]), repr(got))
        finally:
            os.chdir(here)


def stale_used():
    """The Fable review of 2c30391, finding 4 (QUEUE item 100): a class it uses changed after both were
    proved, then the user named alone, or every class named with the user first, with PROOF_CACHE=off.
    Each was PROVED on bc29f3c, on the used class's old model (r1: Dial and Percent, the sample's; UBSan:
    an index 945 of an array of 101) or old laws (planted, p100: Box and Cap, Cap seen through its laws);
    each is refused now, before Lean. Needs Lean (each pair is proved first, in order)."""
    for what, names, rel, old, new in (
            ("r1, its model", ["Percent", "Dial"], "sample/stats/dial.h", "value( raw % 101 ) {}",
             "value( raw % 101 + ( 1 / ( ( raw ^ 123456789 ) | 1 ) ) * 900 ) {}"),
            ("planted (p100), its laws", ["Cap", "Box"], "sample/fable/p100/cap.h", "    if ( n > top ) {",
             "    if ( n == 1000000 ) {\n      return n;\n    }\n    if ( n > top ) {")):
        with tempfile.TemporaryDirectory() as d:
            work = os.path.join(d, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            fable("p100")(work)
            env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), PROOF_CACHE="off")

            def run(*klasses):
                r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + list(klasses), capture_output=True, text=True, env=env)
                return r.returncode, r.stdout + r.stderr
            got, out = run(*names)
            check("fable2 4 (%s): both proved, in order" % what, got == 0, out.strip()[-300:])
            replace(rel, old, new)(work)
            user, used = names[1], names[0]
            for order in ([user], [user, used]):
                got, out = run(*order)
                check("fable2 4 (%s): %s changed, %s named: refused" % (what, used, " ".join(order)),
                      got == 1 and "FAIL: %s: it uses %s, which is not proved yet in this run" % (user, used) in out,
                      "(exit %d) %s" % (got, out.strip()[-300:]))



# The one way a file is read, and the one way Lean runs (the Fable review of 2cf947c: 8 of its 13 findings
# were a list or rule applied in too few places). Every Clang translation unit a part of the prover makes
# is made by subject.parse, which holds every file of the program's in it (subject.hold: accepted.py's
# lists and compiler_chosen); every run of Lean on a file goes through lean.sh, which holds the file to the
# allow-list and runs Lean sealed. Each part that does otherwise is named here with why it may.
PARSE_ELSEWHERE = {
    "subject.py": "hold and parse themselves",
    "clang_edge.py": "its probes: an empty text of its own, to ask Clang its macros and its target",
    "lint.py": "the program around the classes, held by the lint's rules, not read into anything proved",
    "reading.py": "the text prooc.py read and held, in the same run of prove.sh, after it (trusted: imports none of the reader)",
    "cxxtree.py": "the same text, as reading.py",
    "spike-tree/tree.py": "the spike of 2026-11-18, not run by prove.sh",
    "sample/stats/tools/abi_lint.py": "a sample program's own tool, not the prover's",
}
CLANG_READS = re.compile(r"\.parse\s*\(|\.parse\s*(?=[,)\]]|$)|=\s*\w+\.parse\b|[\"']parse[\"']|TranslationUnit\.from_|\bindex\.read\b")     # (a call, a bound method, getattr)
LEAN_ELSEWHERE = {
    "exchange/check.sh": "the course's exchange: the prover's own Lean beside it, under capped.sh; no subject's text",
    "frames/check.sh": "the frames' own Lean, as exchange/check.sh",
    "network-spike/check.sh": "the spike of the network, its own Lean, not run by prove.sh",
    "spike-tree/red.sh": "the spike of 2026-11-18, not run by prove.sh",
    "measure/run_row.sh": "a measurement of the drafts, not a proof: nothing it runs says PROVED",
    "hunt_names.py": "its own Refute.lean, written by it, under capped.sh: a test of the hunt",
    "sample/hello-laws/tools/proofs.sh": "a sample program's own tool, not the prover's",
}
LEAN_RUN = re.compile(r'\$\{?LEAN\}?"?\s+(?!--version\b)[^\s=)|;&]|\$bin/lean\b|\{lean\}|subprocess\.\w+\(\s*\[[^]]*\blean\b(?!\s*,\s*"--version")')
THROUGH_LEAN_SH = re.compile(r'(lean\.sh"?|LEAN_SH|"\{leansh\}")\s*,?\s*\S+\s*,?\s*("\$LEAN"|"\{lean\}"|lean\b)')
LEAN_OWN = re.compile(r'"\$LEAN" (?:-o (\w+)\.olean|-c (\w+)\.c) (\w+)\.lean')


def held_parses():
    """Every Clang parse under prover/ is subject.parse (or subject.hold), but where PARSE_ELSEWHERE says
    why not; and every run of Lean on a file, in prove.sh, draft.py and judge.sh, is lean.sh's, but the
    prelude's compile of the prover's own Lean (LEAN_OWN: prove.sh's cache). A new route to a file, or to Lean, fails here
    until it goes through them or is named with its reason."""
    import glob
    own = {os.path.basename(x)[:-5] for x in glob.glob(os.path.join(HERE, "*.lean"))}
    for root, dirs, files in os.walk(HERE):
        dirs[:] = [x for x in dirs if x not in ("build", "gen", "__pycache__", "red")]
        for f in files:
            if not f.endswith((".py", ".sh")) or f in ("test_prooc.py", "lean.sh"):
                continue
            rel = os.path.relpath(os.path.join(root, f), HERE)
            for n, line in enumerate(open(os.path.join(root, f), encoding="utf-8"), 1):
                code = line.split("#")[0] if f.endswith(".sh") or line.lstrip().startswith("#") else line.split("  #")[0]
                if f.endswith(".py"):
                    clang = code.replace("subject.parse(", "").replace("ap.parse_args", "")
                    if CLANG_READS.search(clang) and not (rel == "subject.py" and ("compiler_free(index.parse(" in code or "tu = index.parse(path, args=args, unsaved_files" in code)):
                        check("held_parses: %s:%d parses with Clang outside subject.parse" % (rel, n), rel in PARSE_ELSEWHERE and rel != "subject.py",
                              line.strip()[:120])
                # Lean: no run of Lean on a file but through lean.sh; in prove.sh, the prelude's compile of the
                # prover's own files (LEAN_OWN: each "$LEAN" on the line one of them)
                code = THROUGH_LEAN_SH.sub("", code)      # (lean.sh, its writable directory and the Lean it is given: not a run of Lean)
                if LEAN_RUN.search(code) and rel not in LEAN_ELSEWHERE:
                    runs = len(re.findall(r'"\$LEAN"\s+(?!--version\b)\S', code))
                    ours = [m for m in LEAN_OWN.finditer(code) if (m.group(1) or m.group(2)) == m.group(3) and m.group(3) in own]
                    check("held_parses: %s:%d runs Lean on a file outside lean.sh" % (rel, n),
                          rel == "prove.sh" and runs > 0 and len(ours) == runs and not LEAN_RUN.search(LEAN_OWN.sub("", code)), line.strip()[:120])
    for f in ("prove.sh", "judge.sh"):     # (lean.sh --draft lets `sorry` through: draft.py's runs alone)
        check("held_parses: %s gives lean.sh no --draft" % f, "--draft" not in open(os.path.join(HERE, f)).read())
    check("held_parses: every reason names a file there", all(os.path.exists(os.path.join(HERE, f)) for f in list(PARSE_ELSEWHERE) + list(LEAN_ELSEWHERE)))

def fable3_check_sh():
    """The Fable review of 2cf947c, finding 14 (QUEUE item 113, plausible, not run by the review): the
    check.sh draft.py writes for an agent ran Lean unsealed and not held to the allow-list, in the domain's
    build/. Here a proof an agent might write there, with a `#eval` that writes a file into build/, is
    checked by that check.sh: on 2cf947c the file is written; now it is refused before Lean runs, and
    nothing is written. Planted beside it: the same by `initialize`. Needs Lean (Gauge is proved first,
    for build/ and the parser)."""
    import glob
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"))
        r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Gauge"], capture_output=True, text=True, env=env, cwd=work)
        check("fable3 14: Gauge proved first", r.returncode == 0, (r.stdout + r.stderr)[-300:])
        cache = os.environ.get("PROVER_CACHE", os.path.join(work, "build", "cache"))
        parse = (glob.glob(os.path.join(cache, "*", "parse")) or [""])[0]
        sys.path.insert(0, work)
        import importlib
        draft = importlib.import_module("draft")
        for what, cmd in (("the review's, #eval", '#eval IO.FS.writeFile "%s" "ran"'),
                          ("planted, initialize", 'initialize IO.FS.writeFile "%s" "ran"')):
            stamp = os.path.join(work, "build", "stamp")
            left = os.path.join(work, "build", "left", "Gauge", "new_safe")
            os.makedirs(left, exist_ok=True)
            open(os.path.join(left, "GaugeProof.lean"), "w").write(open(os.path.join(work, "proofs", "GaugeProof.lean")).read() + "\n" + cmd % stamp + "\n")
            keys = dict(name="new_safe", klass="Gauge", build=os.path.join(work, "build"), lean=LEAN,
                        capped=os.path.join(work, "capped.sh"), leansh=os.path.join(work, "lean.sh"), parse=parse, python=sys.executable)
            open(os.path.join(left, "check.sh"), "w").write(draft.CHECK.format(**keys))
            subprocess.run(["sh", os.path.join(left, "check.sh")], capture_output=True, text=True, env=env, cwd=work)
            said = open(os.path.join(left, ".check.out")).read() if os.path.exists(os.path.join(left, ".check.out")) else ""
            check("fable3 14 (%s): draft's check.sh on a proof that writes into build/: refused, nothing written" % what,
                  not os.path.exists(stamp) and "says what a proof may not" in said, said[-300:])
            if os.path.exists(stamp):
                os.remove(stamp)

def stale_domain(work):
    """f3-stale's Slot and Helper are one domain, the namespace Stale (since 2026-12-30, the unit is the domain):
    Helper's proof keeps a lemma of Slot's model, which only a member of Slot's domain may see. What the cases
    below show is of that domain's own text from one run to the next, so it is shown inside it."""
    for name in ("Slot", "Helper"):
        open(os.path.join(work, "from", name), "w").write("stale/%s.hpp class Stale::%s\n" % (name, name))


def in_namespace(rel, ns):
    """The C++ file's text after its #includes, in the namespace ns."""
    def edit(work):
        path = os.path.join(work, rel)
        lines = open(path).read().split("\n")
        at = next(i for i, line in enumerate(lines) if re.match(r"(class|struct|typedef|template|inline)\b", line))
        open(path, "w").write("\n".join(lines[:at] + ["namespace %s {" % ns, ""] + lines[at:]).rstrip("\n") + "\n\n}\n")
    return edit


def audit_refuses_a_model_beside_laws():
    """The audit's own rule, alone (Audit.lean: a user's proof that imports ULaws may not import UModel):
    since 2026-12-30 prove.sh's stage holds no model of another domain, so Lean stops such a proof before
    the audit reads it, and no run of prove.sh reaches the rule. Here the audit is handed one directly:
    Mark and Keeper proved, then Keeper's proof with `import MarkModel` compiled against the whole of
    build/ (no stage) and the audit run on it. As it is, the audit passes Keeper; with the import, it refuses."""
    with tempfile.TemporaryDirectory() as d:
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"))
        r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Mark", "Keeper"], capture_output=True, text=True, env=env)
        check("the audit alone: Mark and Keeper proved first", r.returncode == 0 and "PROVED Keeper" in r.stdout, (r.stdout + r.stderr)[-300:])
        if r.returncode != 0:
            return
        audit = os.path.join(parse_program()[1], "audit")
        env = dict(os.environ, LEAN_PATH="build", PATH=os.path.dirname(LEAN) + os.pathsep + os.environ["PATH"])
        r = subprocess.run([audit, "Keeper"], capture_output=True, text=True, env=env, cwd=work)
        check("the audit alone: as it is, Keeper's proof is passed", r.returncode == 0 and "REFUSED" not in r.stdout, r.stdout[-300:])
        replace("proofs/KeeperProof.lean", "import KeeperOwed\n", "import KeeperOwed\nimport MarkModel\n")(work)
        r = subprocess.run([LEAN, "-o", "build/KeeperProof.olean", "proofs/KeeperProof.lean"], capture_output=True, text=True, env=env, cwd=work)
        check("the audit alone: outside a stage, Lean compiles Keeper's proof with Mark's model imported", r.returncode == 0, (r.stdout + r.stderr)[-300:])
        if r.returncode != 0:
            return
        r = subprocess.run([audit, "Keeper"], capture_output=True, text=True, env=env, cwd=work)
        check("the audit alone: Keeper's proof imports Mark's model as well as its laws: the audit refuses it",
              r.returncode == 1 and "it imports the model of Mark, which has laws" in r.stdout, "(exit %d) %s" % (r.returncode, (r.stdout + r.stderr)[-300:]))


def fable3_stale():
    """The Fable review of 2cf947c, finding 5 (QUEUE item 108): Slot v1 and Helper proved, Helper's proof
    keeping a lemma of Slot's model; then Slot's C++ changed (v2 lets one more index through) and its
    proof made `Helper.Proof.slot_move_inv`, importing HelperProof. Each with PROOF_CACHE=off, `Slot`
    alone and `Helper Slot` were PROVED on 2cf947c (on build/ oleans an earlier run made of v1; UBSan: an
    index 1592726068 of 4 bytes); each is refused now, before Lean, as `Slot Helper` is. Planted beside it:
    Helper's proof imports SlotOwed in place of SlotModel. Needs Lean (v1 is proved first)."""
    R = os.path.join(FABLE, "f3-stale")
    for what, helper in (("the review's B/stale", "HelperProof.lean"), ("planted, by SlotOwed", "HelperProof.owed.lean")):
        with tempfile.TemporaryDirectory() as d:
            work = os.path.join(d, "w")
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), PROOF_CACHE="off")

            def put(src, dst):
                os.makedirs(os.path.dirname(os.path.join(work, dst)), exist_ok=True)
                shutil.copy(os.path.join(R, src), os.path.join(work, dst))
            stale_domain(work)

            def run(*klasses):
                r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + list(klasses), capture_output=True, text=True, env=env)
                return r.returncode, r.stdout + r.stderr
            put("model/Helper.hpp", "sample/stale/Helper.hpp")
            put("v1/Slot.hpp", "sample/stale/Slot.hpp")
            put("keep/SlotProof.v1.lean", "proofs/SlotProof.lean")
            put("keep/" + helper, "proofs/HelperProof.lean")
            got, out = run("Slot", "Helper")
            check("fable3 5 (%s): v1, Slot then Helper: both proved" % what, got == 0, out.strip()[-300:])
            put("v2/Slot.hpp", "sample/stale/Slot.hpp")
            put("keep/SlotProof.v2.lean", "proofs/SlotProof.lean")
            for order, who in ((["Slot"], "Slot"), (["Helper", "Slot"], "Helper"), (["Slot", "Helper"], "Slot")):
                got, out = run(*order)
                check("fable3 5 (%s): v2, %s: refused, an import of a class not proved before it in this run" % (what, " ".join(order)),
                      got == 1 and "FAIL: %s: the proof says what a proof may not" % who in out and "PROVED Slot" not in out,
                      "(exit %d) %s" % (got, out.strip()[-300:]))

def cache_mistakes():
    """The Fable review of ba540b1, findings 11 and 12 (QUEUE items 129 and 130), each a cache mistake by
    the owner's rule (2026-12-19: "a cache hit is proved already"): repaired in the key and in what build/
    keeps, never by counting a hit for less. Needs Lean (each v1 is proved first).
    11: f3-stale's Slot and Helper, the cache on. Slot v1 and Helper proved; then Slot's C++ changed (v2)
    and its proof made Helper's lemma. `Helper Slot` was PROVED on ba540b1 (UBSan: an index 1592726068 of
    4 bytes): Helper by a hit, its key taken of gen/SlotModel.lean as the run before left it. Now Helper
    has no key until Slot is made in this run, and is refused as with the cache off. Planted: `Helper`
    alone. And a hit still stands: nothing changed, `Slot Helper` again, each as when last proved, and
    build/ keeps no module of Slot's that this run did not make or key.
    12: Slot v2's proof imports SlotClaimsProof, Slot's own, which prove.sh makes after it: build/ held
    v1's, with the lemma. PROVED on ba540b1 with the cache off; now build/ keeps no compiled module of a
    class that is made again, and Lean finds none.
    Planted (the review's plausible 11, run to a witness on fce47cf: Box PROVED, its invariant false in
    g++ after put( 1000000 )): Cap's claims file removed and Cap changed, Cap's ClaimsProof of the run
    before left in build/ and imported by the proof of Box, which uses Cap."""
    red = os.path.join(HERE, "red")
    stale, own, left = "fable-2026-12-18/f3-stale/", "fable-2026-12-19/r4-own/", "fable-2026-12-19/r4-left/"

    def world(d):
        work = os.path.join(d, "w")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))

        def run(cache, *klasses):
            env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), PROOF_CACHE=cache)
            r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + list(klasses), capture_output=True, text=True, env=env)
            return r.returncode, r.stdout + r.stderr

        def put(src, dst):
            os.makedirs(os.path.dirname(os.path.join(work, dst)), exist_ok=True)
            shutil.copy(os.path.join(red, src), os.path.join(work, dst))
        stale_domain(work)
        return work, run, put

    for what, order in (("the review's D-01, Helper Slot", ["Helper", "Slot"]), ("planted, Helper alone", ["Helper"])):
        with tempfile.TemporaryDirectory() as d:
            work, run, put = world(d)
            put(stale + "model/Helper.hpp", "sample/stale/Helper.hpp")
            put(stale + "v1/Slot.hpp", "sample/stale/Slot.hpp")
            put(stale + "keep/SlotProof.v1.lean", "proofs/SlotProof.lean")
            put(stale + "keep/HelperProof.lean", "proofs/HelperProof.lean")
            got, out = run("on", "Slot", "Helper")
            check("review4 11 (%s): v1, Slot then Helper: both proved" % what, got == 0, out.strip()[-300:])
            if order == ["Helper"]:
                # (a module of Slot's that no run here made: as a build/ of an earlier prover might hold)
                shutil.copy(os.path.join(work, "build", "SlotProof.olean"), os.path.join(work, "build", "SlotLawsProof.olean"))
                got, out = run("on", "Slot", "Helper")
                check("review4 11: nothing changed, Slot then Helper again: each a hit, as when last proved",
                      got == 0 and all(("PROVED %s: as when it was last proved here" % c) in out for c in ("Slot", "Helper")),
                      "(exit %d) %s" % (got, out.strip()[-300:]))
                check("review4 11: a hit: build/ keeps no module of Slot's that its key does not hold",
                      not os.path.exists(os.path.join(work, "build", "SlotLawsProof.olean")))
            put(stale + "v2/Slot.hpp", "sample/stale/Slot.hpp")
            put(stale + "keep/SlotProof.v2.lean", "proofs/SlotProof.lean")
            got, out = run("on", *order)
            check("review4 11 (%s): v2, the cache on: Helper is no hit, and is refused as with the cache off" % what,
                  got == 1 and "FAIL: Helper: the proof says what a proof may not" in out and "PROVED" not in out,
                  "(exit %d) %s" % (got, out.strip()[-300:]))
    with tempfile.TemporaryDirectory() as d:
        work, run, put = world(d)
        put(stale + "v1/Slot.hpp", "sample/stale/Slot.hpp")
        put(stale + "keep/SlotProof.v1.lean", "proofs/SlotProof.lean")
        put(own + "claims/Slot.claims.cpp", "claims/Slot.claims.cpp")
        put(own + "keep/SlotClaimsProof.v1.lean", "proofs/SlotClaimsProof.lean")
        got, out = run("off", "Slot")
        check("review4 12 (the review's D-02): v1, Slot and its claims: proved", got == 0, out.strip()[-300:])
        put(stale + "v2/Slot.hpp", "sample/stale/Slot.hpp")
        put(own + "keep/SlotProof.v2.lean", "proofs/SlotProof.lean")
        put(own + "keep/SlotClaimsProof.v2.lean", "proofs/SlotClaimsProof.lean")
        got, out = run("off", "Slot")
        check("review4 12 (the review's D-02): v2, Slot's proof imports its own ClaimsProof, made after it: build/ keeps none, not proved",
              got == 1 and "FAIL: Slot: a proof does not hold (proofs/SlotProof.lean)" in out and "SlotClaimsProof" in out and "PROVED" not in out,
              "(exit %d) %s" % (got, out.strip()[-300:]))
    with tempfile.TemporaryDirectory() as d:
        work, run, put = world(d)
        fable("p100")(work)
        # (Cap with no laws: Box sees its model, so the two are one domain, the namespace Pair, since 2026-12-30;
        # from outside it a Cap with no laws is refused, "the domain alone:" above)
        put(left + "from/Cap", "from/Cap")
        open(os.path.join(work, "from", "Box"), "w").write("fable/p100/box.h class Pair::Box\nuses Cap\n")
        in_namespace("sample/fable/p100/cap.h", "Pair")(work)
        in_namespace("sample/fable/p100/box.h", "Pair")(work)
        replace("claims/Cap.claims.cpp", "for ( Cap c : all<Cap>() )", "for ( Pair::Cap c : all<Pair::Cap>() )")(work)
        put(left + "keep/BoxProof.v1.lean", "proofs/BoxProof.lean")
        os.remove(os.path.join(work, "claims", "Box.claims.cpp"))
        os.remove(os.path.join(work, "proofs", "BoxClaimsProof.lean"))
        got, out = run("off", "Cap", "Box")
        check("review4 plausible 11, planted: v1, Cap with its claims, then Box: proved", got == 0, out.strip()[-300:])
        replace("sample/fable/p100/cap.h", "    if ( n > top ) {", "    if ( n == 1000000 ) {\n      return n;\n    }\n    if ( n > top ) {")(work)
        os.remove(os.path.join(work, "claims", "Cap.claims.cpp"))
        put(left + "keep/BoxProof.v2.lean", "proofs/BoxProof.lean")
        got, out = run("off", "Cap", "Box")
        check("review4 plausible 11, planted: v2, Cap's claims removed, Box's proof imports the CapClaimsProof left in build/: build/ keeps none, not proved",
              got == 1 and "FAIL: Box: a proof does not hold (proofs/BoxProof.lean)" in out and "CapClaimsProof" in out and "PROVED Box" not in out,
              "(exit %d) %s" % (got, out.strip()[-300:]))


# What a file read may be written with (accepted.py; prover/README.md): each form not on a list refused,
# in a file of the program read where it stands (Dial's, sample/stats/dial.h), in one the prover reads as
# its own model (model/Gauge.hpp), and in a claims file (claims/Gauge.claims.cpp); before any of it, each
# a form a review found or the list's own planted case. (klass, file, old, new, what the refusal says)
DIAL = ("Dial", "sample/stats/dial.h", "#include <cstdint>\n")
GAUGE = ("Gauge", "model/Gauge.hpp", "#include <cstdint>\n")
GAUGE_CLAIMS = ("Gauge", "claims/Gauge.claims.cpp", "#include <cstdint>\n")
ACCEPTED_REFUSED = [
    ("#if", DIAL, "#if 1\n#endif\n", "`#if`: a directive not on the list"),
    ("#elif after #ifdef", DIAL, "#ifdef X\n#elif 1\n#endif\n", "`#elif`: a directive not on the list"),
    ("#line", DIAL, "#line 7 \"x.h\"\n", "`#line`: a directive not on the list"),
    ("a line marker that makes the file a system header", DIAL, "# 1 \"x.h\" 3\n", "`#1`: a directive not on the list"),
    ("#pragma pack", GAUGE, "#pragma pack(1)\n", "`#pragma` not in its listed form"),
    ("#pragma push_macro", DIAL, "#pragma push_macro(\"X\")\n", "`#pragma` not in its listed form"),
    ("#include_next", DIAL, "#include_next <cstdint>\n", "`#include_next`: a directive not on the list"),
    ("#include by a macro", DIAL, "#define H <cstdint>\n#include H\n", "`#include` not in its listed form"),
    ("#error", DIAL, "#error no\n", "`#error`: a directive not on the list"),
    ("the null directive", DIAL, "#\n", "`#`: a directive not on the list"),
    ("a directive by `%:`", DIAL, "%:include <cstdint>\n", "a directive by `%:`"),
    ("#undef of a system header's name (the Fable review of ba540b1, 2, planted)", DIAL, "#undef SIZE_MAX\n",
     "#undef SIZE_MAX, a name no file of the program read here #defines"),
    ("a directive after a comment on its line (the Fable review, 3)", DIAL, "/* c */ #ifdef X\n#endif\n", "`#ifdef` not in its listed form"),
    ("a carriage return", DIAL, "\r\n", "the control character"),
    ("a form feed", GAUGE, "\f\n", "the control character"),
    ("a bidi override in a comment (Trojan Source)", DIAL, "/* \u202e x */\n", "reorders or hides text"),
    ("a character beyond ASCII outside a comment", DIAL, "static const char e[] = \"\u00e9\";\n", "beyond ASCII outside a comment"),
    ("a line spliced in a // comment", DIAL, "// a \\\nstatic const int k = 1;\n", "in a `//` comment"),
    ("a line spliced in code", DIAL, "static const int \\\nk = 1;\n", "outside a #define"),
    ("a comment's end made by a splice", DIAL, "/* a *\\\n/ static const int k = 1; */\n", "makes `*/`"),
    ("a digraph", DIAL, "static const int k<:1:> = <%1%>;\n", "a punctuation not on the list"),
    ("an alternative spelling, `and`", DIAL, "static const bool k = true and false;\n", "a keyword not on the list"),
    ("asm", GAUGE, "static inline void f() { asm(\"\"); }\n", "`asm`, a keyword not on the list"),
    ("__attribute__", DIAL, "static int k __attribute__((unused)) = 1;\n", "`__attribute__`"),
    ("_Pragma", DIAL, "_Pragma(\"once\")\n", "`_Pragma`"),
    ("a compiler's builtin, __builtin_expect", DIAL, "static const long k = __builtin_expect(1, 1);\n", "`__builtin_expect`"),
    ("a compiler's macro, __GNUC__ (the Fable review of 2c30391, 3)", DIAL, "static const int k = __GNUC__;\n", "`__GNUC__`"),
    ("a name GNU mode defines, `linux`", DIAL, "static const int linux = 1;\n", "`linux`"),
    ("a later keyword, `requires`", DIAL, "static const int requires = 1;\n", "`requires`"),
    ("an identifier beyond ASCII, by a universal character name", DIAL, "static const int \\u00e9 = 1;\n", "an identifier of other than ASCII"),
    ("a raw string", DIAL, "static const char* r = R\"(x)\";\n", "a literal not in a listed form"),
    ("a u8 string", DIAL, "static const char* r = u8\"x\";\n", "a literal not in a listed form"),
    ("a digit separator", DIAL, "static const int k = 1'000;\n", "a literal not in a listed form"),
    ("an octal number", DIAL, "static const int k = 010;\n", "a literal not in a listed form"),
    ("a suffix of the program's own", DIAL, "constexpr unsigned long long operator\"\" _k(unsigned long long x) { return 7; }\nstatic const unsigned long long k = 1_000;\n",
     "a literal not in a listed form"),
    ("a multi-character character", DIAL, "static const int k = 'ab';\n", "a literal not in a listed form"),
    ("a hex escape", DIAL, "static const char k = '\\x41';\n", "a literal not in a listed form"),
    ("in a claims file, #define", GAUGE_CLAIMS, "#define X 1\n", "`#define`: a directive not on the list"),
    ("in a claims file, a digraph", GAUGE_CLAIMS, "%:include <cstdint>\n", "a directive by `%:`"),
    ("in a claims file, a bidi override", GAUGE_CLAIMS, "// \u2066 x\n", "reorders or hides text"),
    ("in a claims file, _Pragma", GAUGE_CLAIMS, "_Pragma(\"once\")\n", "`_Pragma`"),
    # the review of QUEUE 104 (2026-12-18): each PROVED on its branch before these, and false as g++ built it
    ("an attribute on a method, [[gnu::const]] (the review of QUEUE 104, 1)", DIAL,
     "struct K { [[gnu::const, gnu::noinline]] unsigned f() const noexcept { return 1; } };\n", "an attribute not on the list"),
    ("an attribute with a comment between its brackets (the review of QUEUE 104, 2)", DIAL,
     "inline void f( unsigned n ) noexcept { [ /* a note */ [gnu::assume( n < 4u )]]; }\n", "an attribute not on the list"),
    ("a name pasted by ## (the review of QUEUE 104, 3)", GAUGE, "#define GAUGE_GLUE( a, b ) a##b\n", "`##`, a punctuation not on the list"),
    ("planted: a string made by # in a #define", DIAL, "#define STR( a ) #a\n", "`#`, a punctuation not on the list"),
    ("planted: alignas of a type", DIAL, "struct K { alignas( long double ) unsigned char b[16]; };\n", "`alignas` not in its listed form"),
    ("planted: [[noreturn]]", DIAL, "[[noreturn]] void stop() noexcept;\n", "an attribute not on the list"),
    ("a system header's macro not listed, in a class of model/", GAUGE, "static const unsigned long long K = UINTPTR_MAX;\n",
     "the macro UINTPTR_MAX, a system header's not listed"),
    ("a splice with spaces after its `\\`, in a // comment (the review of QUEUE 104, 7)", DIAL, "// a \\  \nstatic const int k = 1;\n",
     "in a `//` comment"),
    ("an octal escape after \\0 in a string (the review of QUEUE 104, 8)", DIAL, "static const char* s = \"\\012\";\n",
     "a literal not in a listed form"),
    ("planted: `module`, a later standard's word", DIAL, "static const int module = 1;\n", "`module`, a name reserved")]
ACCEPTED_READ = [
    ("a character beyond ASCII in a comment", DIAL, "/* \u00e9 \u2014 */\n"),
    ("a splice in a /* */ comment", DIAL, "/* a \\\n b */\n"),
    ("a #define continued", DIAL, "#define SUM(a, b) \\\n  ((a) + (b))\n#undef SUM\n"),
    ("#ifdef and #else on a name a file defines, with a trailing comment", DIAL, "#define Y 1\n#ifdef Y // y\n#else\n#endif /* y */\n"),
    ("literals of every listed form", DIAL, "static const unsigned long long k[] = { 0, 7u, 0x1FULL, 10LL, 3lu };\n"
     "static const char c[] = { 'a', '\\0', '\\n' };\nstatic const char* t = \"a\\tb\\\"\";\nstatic const double h = 0.5;\n")]


def accepted_cases():
    """What a file read may be written with (accepted.py): ACCEPTED_REFUSED each refused, read only, no
    Lean; ACCEPTED_READ each read as before; and the README's table as the lists are."""
    readme = open(os.path.join(HERE, "README.md"), encoding="utf-8").read()
    table = subprocess.run([sys.executable, os.path.join(HERE, "accepted.py"), "--table"], capture_output=True, text=True).stdout
    check("accepted: prover/README.md shows the lists as accepted.py holds them (accepted.py --table)", table and table in readme,
          "README.md, *What a file read may be written with*: paste `python prover/accepted.py --table`")
    nodrop = subprocess.run([sys.executable, os.path.join(HERE, "claims_reader.py"), "--no-drop-table"], capture_output=True, text=True).stdout
    check("no drop: prover/README.md shows what a reader may leave unread as claims_reader.NO_DROP holds it", nodrop and nodrop in readme,
          "README.md, *What a file read may be written with*: paste `python prover/claims_reader.py --no-drop-table`")
    # every reason a reader gives for a cursor it leaves unread is one of NO_DROP's (step, judged, reader.no_drop)
    import claims_reader
    src = open(os.path.join(HERE, "claims_reader.py")).read()
    body = src[src.index("def step(c, up):"):src.index("def no_drop(body, used, where):")]
    rsrc = open(os.path.join(HERE, "reader.py")).read()
    rbody = rsrc[rsrc.index("def no_drop(body, tree, what, also=()):"):rsrc.index("def named_in(c, only):")]
    said = set(re.findall(r'return "([a-z ]+)"', body)) | set(re.findall(r'why = "([a-z ]+)"', rbody))
    check("no drop: every reason the readers give is on NO_DROP (%d)" % len(said), said and said <= set(claims_reader.NO_DROP),
          ", ".join(sorted(said - set(claims_reader.NO_DROP))))
    for what, (klass, rel, at), text, expect in ACCEPTED_REFUSED:
        got, out = prove(with_env(replace(rel, at, at + text), READ_ONLY="claims" if rel.startswith("claims/") else "1"), klass)
        check("accepted: %s: refused" % what, got != 0 and expect in out, "(exit %d) %s" % (got, out.strip()[-300:]))
    # a file of model/ the class includes is the program's, held to every list: not the prover's own because it
    # is where the prover's own are (the review of QUEUE 104, 4)
    def sneak(work):
        open(os.path.join(work, "model", "Sneak.hpp"), "w").write("#pragma once\n#ifdef __clang__\n#define SPAN 0u\n#else\n#define SPAN 3u\n#endif\n")
        replace("model/Gauge.hpp", "#include <cstdint>\n", "#include <cstdint>\n#include \"Sneak.hpp\"\n")(work)
    got, out = prove(with_env(sneak, READ_ONLY="1"), "Gauge")
    check("accepted: a file of model/ not the prover's own, included, held to the lists (the review of QUEUE 104, 4): refused",
          got != 0 and "Sneak.hpp:2: `__clang__`, a name reserved" in out, "(exit %d) %s" % (got, out.strip()[-300:]))
    import claims_reader
    have = {d: sorted(f for f in os.listdir(os.path.join(HERE, d)) if f.endswith(".h") or f == "Bytes.hpp") for d in claims_reader.TRUSTED_FILES}
    check("accepted: claims_reader.TRUSTED_FILES names each .h of model/ and trusted/, and model/Bytes.hpp, and no other", have ==
          {d: sorted(n) for d, n in claims_reader.TRUSTED_FILES.items()}, str(have))
    for what, (klass, rel, at), text in ACCEPTED_READ:
        got, out = prove(with_env(replace(rel, at, at + text), READ_ONLY="1"), klass)
        check("accepted: %s: read" % what, got == 0, "(exit %d) %s" % (got, out.strip()[-300:]))

def fable_reads():
    """QUEUE items 91, 93 and 95 (FABLE_READS): each read on 35ce532 (and so PROVED where the review
    proved it), refused now, before Lean. Read only, no Lean."""
    for what, klass, case, ro, code, expect in FABLE_READS:
        got, out = prove(with_env(fable(case), READ_ONLY=ro), klass)
        check("fable %s: refused" % what, got == code and expect in out, "(exit %d) %s" % (got, out.strip()[-300:]))


# One walk (the Fable review of 2cf947c, findings 1 and 2: an exchange's claims reader applied neither
# NO_DROP nor the storage-class check): every reader of C++ reads a body through claims_reader.held. Held
# two ways. By its words: no reader defines a walk of its own (a `def no_drop` or `def held` outside
# claims_reader.py, or a `def check(c, up)` beside one), and each reader calls held. By running: each
# reader is run on the samples with clang's Cursor.get_children watched (a sitecustomize put on
# PYTHONPATH for the run alone), and within the span of a class or claims file a reader walks, every
# statement or expression it looks into lies under a body held was given, or is a block whose every
# statement does: a reader that read a body some other way would look into it outside held.
WALK_HOOK = """import atexit, json, os, sys
import clang.cindex as ci
_seen = {}
_orig = ci.Cursor.get_children
def _span(c):
    f = c.extent.start.file
    return (os.path.realpath(f.name), c.extent.start.offset, c.extent.end.offset) if f is not None else None
def get_children(self):
    try:
        if self.kind.is_expression() or self.kind.is_statement():
            at = _span(self)
            if at is not None:
                _seen[at] = (self.kind.name, [_span(x)[1:] for x in _orig(self) if _span(x)] if self.kind == ci.CursorKind.COMPOUND_STMT else None)
    except Exception:
        pass
    return _orig(self)
ci.Cursor.get_children = get_children
def _dump():
    cr = sys.modules.get("claims_reader")
    with open(os.path.join(os.environ["WALK_LOG"], "%d.json" % os.getpid()), "w") as out:
        json.dump({"argv": sys.argv, "read": [list(k) + list(v) for k, v in _seen.items()],
                   "walked": list(getattr(cr, "WALKED", [])) if cr else []}, out)
atexit.register(_dump)
"""


def walk_outside(log):
    """Of the runs logged in `log`, each statement or expression looked into inside a block (a body) that
    is not under one of held's bodies, within the span a reader walked in that file: [(program, file,
    offset, kind, text)]. (A declaration's value read outside any body, a constant or an array's length,
    is read as one literal, reader.plain_literal, and is not a body.)"""
    out = []
    for p in sorted(os.listdir(log)):
        d = json.load(open(os.path.join(log, p)))
        walked = d["walked"]
        span = {}
        for f, a, b in walked:
            lo, hi = span.get(f, (a, b))
            span[f] = (min(lo, a), max(hi, b))
        read = {(f, a, b): (k, ch) for f, a, b, k, ch in d["read"]}

        def under(f, a, b):
            if any(f == x and wa <= a and b <= wb for x, wa, wb in walked):
                return True
            k, ch = read.get((f, a, b), (None, None))
            return k == "COMPOUND_STMT" and ch is not None and all(under(f, ca, cb) for ca, cb in ch)
        blocks = [(f, a, b) for (f, a, b), (k, _) in read.items() if k == "COMPOUND_STMT"]
        for (f, a, b), (k, _) in read.items():
            if f in span and span[f][0] <= a and b <= span[f][1] and not under(f, a, b) \
                    and any(f == x and xa <= a and b <= xb for x, xa, xb in blocks):
                text = open(f, encoding="utf-8", errors="replace").read()[a:b] if os.path.exists(f) else ""
                out.append((os.path.basename(d["argv"][0]), os.path.basename(f), a, k, text[:60]))
    return out


def one_walk():
    """Every reader reads C++ through claims_reader.held (above): by the readers' words, and by running them."""
    for name in ("reader.py", "claims_reader.py", "exchange_claims.py", "claims.py", "subject.py", "prooc.py", "laws.py"):
        text = open(os.path.join(HERE, name)).read()
        own = [w for w in ("def no_drop(", "def held(", "def check(c, up)") if w in text]
        check("one walk: %s defines no walk of its own" % name,
              name == "claims_reader.py" and own == ["def no_drop(", "def held(", "def check(c, up)"] or (name != "claims_reader.py" and not own)
              or (name == "reader.py" and own == ["def no_drop("]), own)
    for name in ("reader.py", "claims_reader.py", "exchange_claims.py"):
        check("one walk: %s reads through held" % name, "held(" in open(os.path.join(HERE, name)).read())
    with tempfile.TemporaryDirectory() as d:
        work, hook, log = os.path.join(d, "w"), os.path.join(d, "hook"), os.path.join(d, "log")
        shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
        os.makedirs(hook)
        os.makedirs(log)
        open(os.path.join(hook, "sitecustomize.py"), "w").write(WALK_HOOK)
        env = dict(os.environ, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="claims",
                   WALK_LOG=log, PYTHONPATH=hook)
        # (a class of model/, from/ with laws, a template, a function, a buffer, ends of an exchange, a used class)
        classes = "Gauge Percent Dial Score bounded_of Tank fits Holder Head Sender Receiver Mark Keeper".split()
        r = subprocess.run(["sh", os.path.join(work, "prove.sh")] + classes, capture_output=True, text=True, env=env, cwd=work)
        check("one walk: the classes read, watched", r.returncode == 0, (r.stdout + r.stderr)[-300:])
        for x, ea, eb, more in (("Sender_Receiver", "Sender", "Receiver", ["--codec", "Head"]),
                                ("FramedSender_FramedReceiver", "FramedSender", "FramedReceiver", ["--frames"])):
            g = os.path.join(d, "g" + x)
            os.makedirs(g)
            for e in (ea, eb):
                shutil.copy(os.path.join(HERE, "gen", e + ".tree"), g)
            src = {"Sender": "exchange/sender.h", "Receiver": "exchange/receiver.h",
                   "FramedSender": "frames/sender.h", "FramedReceiver": "frames/receiver.h"}
            r = subprocess.run([sys.executable, os.path.join(work, "exchange_claims.py"), os.path.join(work, "claims", x + ".claims.cpp"),
                                "--ends", ea, eb, *more, "--named", "%s=%s::%s" % (ea, "Post" if ea == "Sender" else "Framed", ea),
                                "--named", "%s=%s::%s" % (eb, "Post" if ea == "Sender" else "Framed", eb), "--file", "%s=%s" % (ea, os.path.join(work, "sample", src[ea])),
                                "--file", "%s=%s" % (eb, os.path.join(work, "sample", src[eb])),
                                "-I" + os.path.join(work, "model"), "-I" + os.path.join(work, "sample"), "-o", g],
                               capture_output=True, text=True, env=env)
            check("one walk: %s's claims read, watched" % x, r.returncode == 0, r.stderr[-300:])
        runs = [json.load(open(os.path.join(log, p)))["argv"][0] for p in os.listdir(log)]
        check("one walk: each reader was watched holding what it read",
              all(any(os.path.basename(a) == n for a in runs) for n in ("prooc.py", "claims.py", "exchange_claims.py"))
              and all(json.load(open(os.path.join(log, p)))["walked"] for p in os.listdir(log)
                      if os.path.basename(json.load(open(os.path.join(log, p)))["argv"][0]) in ("prooc.py", "claims.py", "exchange_claims.py")),
              sorted(set(os.path.basename(a) for a in runs)))
        outside = walk_outside(log)
        check("one walk: nothing a reader read lies outside a body held walked", not outside, "%d, the first: %r" % (len(outside), outside[:8]))


def reader_no_drop_cases():
    """docs/QUEUE.md item 71 (READER_DROPS, REVIEWED_71, above). Read only, no Lean."""
    for what, klass, sample, expect in REVIEWED_71:
        rc, out = prove(with_env(replace(*sample), READ_ONLY="1"), klass)
        check("reader: no drop: the review, %s: refused" % what, rc != 0 and expect in out, "(exit %d) %s" % (rc, out.strip()[-300:]))
    for what, klass, sample, faults, expect, now in READER_DROPS:
        edit = replace(*sample)
        planted = [replace(*f) for f in faults]
        rc, out = prove(with_env(both(edit, *planted, replace(*NO_CHECK)), READ_ONLY="1"), klass)
        check("reader: no drop: %s: planted, and the check out: read" % what, rc == 0 and "READ " + klass in out,
              "(exit %d) %s" % (rc, out.strip()[-300:]))
        rc, out = prove(with_env(both(edit, *planted), READ_ONLY="1"), klass)
        check("reader: no drop: %s: planted: refused" % what, rc != 0 and expect in out, "(exit %d) %s" % (rc, out.strip()[-300:]))
        rc, out = prove(with_env(edit, READ_ONLY="1"), klass)
        check("reader: no drop: %s: as the reader is: %s" % (what, now),
              (rc == 0 and "READ " + klass in out) if now == "read" else rc != 0, "(exit %d) %s" % (rc, out.strip()[-300:]))


# A use of a local, a parameter or a method is bound by Clang's declaration (BodyReader.local, decl_of,
# method_of), never its spelling (the owner, 2026-12-16). Seen failing on 88ebf8b's reader.py (26 lines).
SPELLED = [re.compile(r"self\.(objects|made|views|raw|closed_locals|unread|filled)\b[^\n]*\.spelling\b"),
           re.compile(r"\b(ready|ready_of\([^)]*\))\.get\([^)]*spelling"),
           re.compile(r"Name\(named\(\w+(\[0\])?\.spelling\), *(\"param\"|\"local\"|\"object\"|what)")]


def tree_names(gen=os.path.join(HERE, "gen")):
    """Every name a tree holds is bound to a declaration (docs/QUEUE.md item 62): of each gen/C.tree, a
    Name's decl, a field's, a method's, a class's and a closed set's, and each name a node holds as a
    string (cxx.Node.decls: every one cxx.FIELD_NAMED and PARAM_NAMED list, and each a declaration
    in the body makes); and where each says, the text read has that name's spelling. (Seen red,
    2026-12-16: the 12 windows a method hands on whole had no decl; a class whose methods say pre(...)
    had its decls in the .read.hpp's text, said of the .hpp's file: 154 of 1,075.)"""
    import cxx
    texts = {}

    def at(decl, spelling):
        path, off = decl.rsplit(":", 1)
        full = os.path.join(HERE, path)
        if full not in texts:
            texts[full] = open(full, "rb").read() if os.path.exists(full) else None
        t = texts[full]
        return t is not None and t[int(off):int(off) + len(spelling.encode())] == spelling.encode()

    def value(node, key):
        parts = key.split(".")
        v = getattr(node, parts[0])
        for i in parts[1:]:
            v = v[int(i)]
        return v

    must = {cxx.Decl: ("x",), cxx.ViewDecl: ("x",), cxx.ObjDecl: ("x",), cxx.Gives: ("x",), cxx.LocalDo: ("x",),
            cxx.OtherCall: ("obj",), cxx.Getter: ("method",), cxx.Virtual: ("closed", "method"),
            cxx.MakeShared: ("closed",), cxx.OutCall: ("name",)}
    bad, seen = [], 0
    for f in sorted(os.listdir(gen)):
        if not f.endswith(".tree"):
            continue
        k = treefile.read(open(os.path.join(gen, f), encoding="utf-8").read())
        for x in treefile.objects(k):
            name = type(x).__name__
            if name in ("Name", "Field"):
                seen += 1
                if not x.decl or not at(x.decl, x.x if name == "Name" else x.name):
                    bad.append("%s: %s %s at %r" % (f, name, getattr(x, "x", getattr(x, "name", "")), x.decl))
            elif name in ("Method", "Klass", "Closed"):
                seen += 1
                if not getattr(x, "decl", ""):
                    bad.append("%s: %s %s, no decl" % (f, name, x.name))
            if not isinstance(x, cxx.Node):
                continue
            keys = [a for a in cxx.FIELD_NAMED.get(type(x), ()) + cxx.PARAM_NAMED.get(type(x), ()) + must.get(type(x), ())
                    if getattr(x, a) is not None]
            for key in list(dict.fromkeys(keys + list(x.decls))):
                seen += 1
                v = value(x, key)
                v = getattr(v, "name", v)       # (a method a node holds: its name)
                if key not in x.decls or not (at(x.decls[key], v) or (name == "OtherCall" and x.fn)):
                    bad.append("%s: %s.%s %r at %r" % (f, name, key, v, x.decls.get(key)))
    check("every name a tree holds is bound to a declaration of its spelling (%d)" % seen, not bad and seen > 0,
          "%d not: %s" % (len(bad), "; ".join(bad[:6])))
    doc = json.loads(open(os.path.join(gen, "Gauge.tree"), encoding="utf-8").read())
    del doc["klass"]["seen_by_laws"]
    try:
        treefile.read(json.dumps(doc))
        refused = False
    except ValueError:
        refused = True
    check("a tree that says not what the class sees through laws is refused, not read as seeing none", refused)


def refused_as_written(gen=os.path.join(HERE, "gen")):
    """What exchange.py refuses, it finds in the tree (exchange.secret_in, key_in, bytes_in); before
    item 62 it found it in the model's text. Of every tree: a model whose text, or a used model's,
    says `Network.Ops.secret`, `.secret_number` or `.key`, or whose own text says `Prooc.Bytes`, is
    refused by the tree too, so a node the model comes to write those of is not let through by the
    exchange (the fresh review of item 62, 2026-12-16, 1). (Seen red, 2026-12-16, with each of the three
    made to find nothing: 22 classes.)"""
    import exchange

    def texts(name, seen):
        if name in seen or not os.path.exists(os.path.join(gen, name + "Model.lean")):
            return ""
        seen.add(name)
        t = open(os.path.join(gen, name + "Model.lean"), encoding="utf-8").read()
        return t + "".join(texts(u, seen) for u in re.findall(r"^import (\w+)Model$", t, re.M))

    bad, n = [], 0
    for f in sorted(os.listdir(gen)):
        if not f.endswith(".tree") or not os.path.exists(os.path.join(gen, f[:-5] + "Model.lean")):
            continue
        n += 1
        k = treefile.read(open(os.path.join(gen, f), encoding="utf-8").read())
        own, every = open(os.path.join(gen, k.name + "Model.lean"), encoding="utf-8").read(), texts(k.name, set())
        for what, said, refused in (("secret", re.search(r"Network\.Ops\.(secret|secret_number)\b", every), exchange.secret_in(k) is not None),
                                    ("key", "Network.Ops.key" in every, exchange.key_in(k) is not None),
                                    ("bytes", "Prooc.Bytes" in own, exchange.bytes_in(k))):
            if said and not refused:
                bad.append("%s (%s)" % (k.name, what))
    check("what the exchange refuses by a model's text, it refuses by the tree (%d classes)" % n, n and not bad, "; ".join(bad))


def stages_alone(gen=os.path.join(HERE, "gen")):
    """Each stage after the reader, run alone from the saved trees in a directory that holds nothing
    else (docs/QUEUE.md item 62), writes what is in gen/, byte for byte: stage.py's model, owed, laws
    and compare of every class; laws.py --domain of each with laws (and its claims part); exchange.py of
    the two exchanges. (Seen red, 2026-12-16: a model whose header the tree did not hold.)"""
    trees = sorted(f for f in os.listdir(gen) if f.endswith(".tree"))
    with tempfile.TemporaryDirectory() as d:
        for f in trees:
            shutil.copy(os.path.join(gen, f), d)
        for s in ("model", "owed", "laws", "compare"):
            out = os.path.join(d, s)
            r = subprocess.run([sys.executable, os.path.join(HERE, "stage.py"), s] + [os.path.join(d, f) for f in trees] + ["-o", out],
                               capture_output=True, text=True)
            made = sorted(os.listdir(out)) if os.path.isdir(out) else []
            differ = [m for m in made if not os.path.exists(os.path.join(gen, m))
                      or open(os.path.join(out, m), "rb").read() != open(os.path.join(gen, m), "rb").read()]
            check("stage %s alone, from the %d trees: %d files, each as gen/ has it" % (s, len(trees), len(made)),
                  r.returncode == 0 and made and not differ, (r.stdout + r.stderr)[-300:] + " differ: %s" % differ[:5])
        lawful = [f[:-len(".tree")] for f in trees if treefile.read(open(os.path.join(gen, f), encoding="utf-8").read()).laws_self]
        out = os.path.join(d, "domain")
        os.makedirs(out)
        bad = []
        for c in sorted(lawful):
            shutil.copy(os.path.join(gen, c + ".tree"), out)
            claims = os.path.join(HERE, "claims", c + ".claims.cpp")
            if os.path.exists(claims):
                shutil.copy(os.path.join(gen, c + "Laws.claims.part"), out)
            r = subprocess.run([sys.executable, os.path.join(HERE, "laws.py"), "--domain", c, "-o", out]
                               + (["--claims", claims] if os.path.exists(claims) else []), capture_output=True, text=True)
            for m in ("Laws.lean", "LawsOwed.lean", "LawsProof.lean"):
                if r.returncode != 0 or open(os.path.join(out, c + m), "rb").read() != open(os.path.join(gen, c + m), "rb").read():
                    bad.append(c + m + (" " + (r.stdout + r.stderr)[-200:] if r.returncode else ""))
        check("laws.py --domain alone, from the tree and the claims part, of %d classes: as gen/ has it" % len(lawful),
              lawful and not bad, "; ".join(bad[:5]))
        out = os.path.join(d, "exchange")
        os.makedirs(out)
        bad = []
        for a, b, more in (("Sender", "Receiver", ["--codec", "Head"]), ("FramedSender", "FramedReceiver", ["--frames"])):
            for c in (a, b, more[1] if more[0] == "--codec" else None):
                if c:
                    shutil.copy(os.path.join(gen, c + ".tree"), out)
            r = subprocess.run([sys.executable, os.path.join(HERE, "exchange.py"), a, b] + more + ["-o", out], capture_output=True, text=True)
            x = "%s_%sExchange.lean" % (a, b)
            if r.returncode != 0 or open(os.path.join(out, x), "rb").read() != open(os.path.join(gen, x), "rb").read():
                bad.append(x + " " + (r.stdout + r.stderr)[-200:])
        check("exchange.py alone, from the ends' trees: as gen/ has it", not bad, "; ".join(bad))


# The reading checked (docs/QUEUE.md item 63): a wrong reading of a class whose reading is checked, each
# refused by the kernel at the theorem that is there for it. (class, what, the edit to the copy, the
# file its compile must fail in, the theorem it must fail at): a mutant of the writer (measure/mutate.py)
# makes the model other than the C++ means, refused by M_agrees; a tree edited to another parse, by M_text.
READING_REDS = [
    ("Gauge", "A23: the model's unsigned `<=` written `<` (Gauge's invariant)", mutant("A23"), "Proof", "invariant_agrees"),
    ("Bits", "A15: the model's `|` and `^` swapped (put)", mutant("A15"), "Proof", "put_agrees"),
    ("Gauge", "the tree's `>` copied as `>=` (set)", None, "Proof", "set_text"),
    ("Gauge", "the tree binds `value` in set to setLimit's parameter", None, "Proof", "set_text"),
    # The review of 2026-12-16 (each was a false "reading checked" before Cxx.lean's printer held it):
    ("Gauge", "the tree takes set's `level = value` into its `if`, with no braces", None, "Proof", "set_text"),
    ("Gauge", "the tree puts all of set's body in its qualifiers, and none in its body", None, "Proof", "set_text"),
]

# What reading.py must refuse to state (the review of 2026-12-16): words that mean other than they say.
READING_REFUSED = [
    ("a macro used in the class", "#define T32 level = 5; uint32_t\n", "T32 x = 1;", ""),
    ("a preprocessor directive in the class", "", "uint32_t x = 1;", "#if 1\n#endif\n"),
    ("a preprocessor directive in the class", "", "uint32_t x = 1;", "%:if 0\n  uint32_t g() noexcept { return 1; }\n%:endif\n"),
    ("the field level is a bit-field", "", "uint32_t x = 1;", ""),
]


def reading_reds():
    """Each wrong reading of READING_REDS, in a copy of this directory: the class read (READ_ONLY), its
    model, what its reading owes and the reading's proof compiled; as it is, each accepted; so changed,
    refused at the theorem named."""
    with tempfile.TemporaryDirectory() as d:
        pre = os.path.join(d, "prelude")
        os.makedirs(pre)
        for m in ("ProocCore", "Prooc", "Cxx"):
            shutil.copy(os.path.join(HERE, m + ".lean"), pre)
            subprocess.run(["sh", os.path.join(HERE, "capped.sh"), LEAN, "-o", m + ".olean", m + ".lean"], cwd=pre,
                           env=dict(os.environ, LEAN_PATH="."), capture_output=True, check=True)
        tree_edits = {"the tree's `>` copied as `>=` (set)": ('(.bin .gt (.name "value" 462)', '(.bin .ge (.name "value" 462)'),
                      "the tree binds `value` in set to setLimit's parameter": ('(.set "level" 804 (.name "value" 462))', '(.set "level" 804 (.name "value" 569))'),
                      "the tree takes set's `level = value` into its `if`, with no braces": (
                          '(.block (.seq (.ite (.bin .gt (.name "value" 462) (.name "limit" 822)) (.set "value" 462 (.name "limit" 822)) false Cxx.Stmt.skip) (.set "level" 804 (.name "value" 462))))',
                          '(.block (.ite (.bin .gt (.name "value" 462) (.name "limit" 822)) (.seq (.set "value" 462 (.name "limit" 822)) (.set "level" 804 (.name "value" 462))) false Cxx.Stmt.skip))'),
                      "the tree puts all of set's body in its qualifiers, and none in its body": (
                          'quals := ["noexcept"]\n  body := (.block (.seq (.ite (.bin .gt (.name "value" 462) (.name "limit" 822)) (.set "value" 462 (.name "limit" 822)) false Cxx.Stmt.skip) (.set "level" 804 (.name "value" 462))))',
                          'quals := tokens_set.drop 8\n  body := Cxx.Stmt.skip')}
        for i, (klass, what, edit, part, theorem) in enumerate([(c, "as it is", None, None, None) for c in ("Gauge", "Bits")] + READING_REDS):
            work = os.path.join(d, "w%d" % i)
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
            if edit:
                edit(work)
            env = dict(os.environ, LEAN=LEAN, PYTHON=sys.executable, SUBJECT=os.path.join(work, "sample"), READ_ONLY="1")
            r = subprocess.run(["sh", "prove.sh", klass], cwd=work, capture_output=True, text=True, env=env)
            proof = os.path.join(work, "gen", "Reading", klass + "Proof.lean")
            if what in tree_edits:
                old, new = tree_edits[what]
                text = open(proof).read()
                assert text.count(old) == 1, (what, old)
                open(proof, "w").write(text.replace(old, new))
            build = os.path.join(work, "build")
            os.makedirs(os.path.join(build, "Reading"), exist_ok=True)
            for f in os.listdir(pre):
                if f.endswith(".olean"):
                    shutil.copy(os.path.join(pre, f), build)
            out, failed = r.stdout + r.stderr, None
            for src, dst in (("gen/%sModel.lean" % klass, "build/%sModel.olean" % klass),
                             ("gen/Reading/%sOwed.lean" % klass, "build/Reading/%sOwed.olean" % klass),
                             ("gen/Reading/%sProof.lean" % klass, "build/Reading/%sProof.olean" % klass)):
                if r.returncode or not os.path.exists(os.path.join(work, src)):
                    failed = failed or "not written"
                    break
                c = subprocess.run(["sh", os.path.join(HERE, "capped.sh"), LEAN, "-o", dst, src], cwd=work, capture_output=True,
                                   text=True, env=dict(os.environ, LEAN_PATH="build"))
                if c.returncode:
                    at = re.search(r"%s:(\d+):\d+: error" % re.escape(src), c.stdout + c.stderr)
                    lines = open(os.path.join(work, src)).read().split("\n")
                    named = [l.split()[1] for l in lines[:int(at.group(1))] if l.startswith("theorem ")] if at else []
                    failed = "%s, at %s" % (src.split("/")[-1][:-len(".lean")], named[-1].strip("«»") if named else "?")
                    out = c.stdout + c.stderr
                    break
            if edit is None and what == "as it is":
                check("reading: %s's reading, as it is, is checked by the kernel" % klass, failed is None, out[-300:])
            else:
                want = "%s%s, at %s" % (klass, part, theorem)
                check("reading red: %s: %s: refused (%s)" % (klass, what, failed), failed == want, out[-300:])
        for i, (why, define, decl, directive) in enumerate(READING_REFUSED):
            src = os.path.join(d, "R%d.hpp" % i)
            field = "uint32_t level : 4;" if "bit-field" in why else "uint32_t level;"
            open(src, "w").write("#pragma once\n#include <cstdint>\n%sclass R\n{\npublic:\n  R() noexcept { level = 0; }\n"
                                 "%s  uint32_t h() noexcept { %s return level; }\n  bool invariant() const { return true; }\n"
                                 "private:\n  %s\n};\n" % (define, directive, decl, field))
            r = subprocess.run([sys.executable, os.path.join(HERE, "reading.py"), src, "--class", "R", "-o", os.path.join(d, "o%d" % i)],
                               capture_output=True, text=True)
            check("reading refused: %s" % why, r.returncode == 3 and why in r.stdout + r.stderr, (r.stdout + r.stderr)[-200:])


def laws_from_source(gen=os.path.join(HERE, "gen")):
    """Whether a domain's laws hold its claims is its claims file's to say (laws.py --claims), not
    what gen/ holds: a part an earlier claims file left there, its file since removed, is not read,
    and a claims file whose part was never written is refused. (Seen red 2026-12-16: laws.py read
    Jar's stale part, and Jar's laws kept claims it no longer had.)"""
    with tempfile.TemporaryDirectory() as d:
        for f in ("Jar.tree", "JarLaws.claims.part"):
            shutil.copy(os.path.join(gen, f), d)
        run = lambda *more: subprocess.run([sys.executable, os.path.join(HERE, "laws.py"), "--domain", "Jar", "-o", d] + list(more),
                                           capture_output=True, text=True)
        r = run()
        text = open(os.path.join(d, "JarLaws.lean")).read() if r.returncode == 0 else ""
        check("laws: Jar with no claims file, its old claims part left in gen/: its laws hold no claim",
              r.returncode == 0 and "claimed:" not in text and "claimed:" in open(os.path.join(gen, "JarLaws.lean")).read(), (r.stdout + r.stderr)[-200:])
        os.remove(os.path.join(d, "JarLaws.claims.part"))
        r = run("--claims", os.path.join(HERE, "claims", "Jar.claims.cpp"))
        check("laws: Jar's claims file given, its part never written: refused", r.returncode != 0 and "has not been read" in r.stdout + r.stderr,
              (r.stdout + r.stderr)[-200:])


def capped_lean():
    """Every Lean the prover starts runs under a 2 GB cap of its own (capped.sh; the owner, 2026-12-14):
    a run that would pass it is killed; draft.py's runs (its `*.try.lean`, seen 2026-12-16 running
    uncapped) are in a scope whose memory.max is 2 GB; and prove.sh, judge.sh and the checks of the
    network, the exchange and Frames start none but through it. Where LEAN_CAP=none (a CI runner,
    which needs no cap) it says so, and checks instead that capped.sh passes the program through."""
    if os.environ.get("LEAN_CAP") == "none":
        r = subprocess.run(["sh", os.path.join(HERE, "capped.sh"), "sh", "-c", "echo through; exit 7"], capture_output=True, text=True)
        check("capped: uncapped by choice (LEAN_CAP=none): capped.sh passes the program through, its exit code (%d) and output" % r.returncode,
              r.returncode == 7 and r.stdout == "through\n", (r.stdout + r.stderr)[-200:])
    else:
        with tempfile.TemporaryDirectory() as d:
            big = os.path.join(d, "Big.lean")
            open(big, "w").write("#eval (Array.replicate 350000000 (0 : Nat)).size\n")      # 2.8 GB of pointers, at once
            r = subprocess.run(["sh", os.path.join(HERE, "capped.sh"), LEAN, big], capture_output=True, text=True, cwd=d)
            check("capped: a Lean that would take 2.8 GB is killed at the cap (exit %d)" % r.returncode,
                  r.returncode != 0 and "350000000" not in r.stdout, (r.stdout + r.stderr)[-200:])
            fake = os.path.join(d, "lean")         # a "Lean" that says the cap of the cgroup it runs in
            open(fake, "w").write("#!/bin/sh\ncat /sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)/memory.max\n")
            os.chmod(fake, 0o755)
            import draft
            cwd = os.getcwd()
            os.chdir(d)
            try:
                os.makedirs("gen")     # (through lean.sh, as `alone` runs each try; a gen/ file, which lean.sh does not hold to the allow-list)
                shutil.copy(big, os.path.join("gen", "Big.lean"))
                said = draft.failing(fake, os.path.join("gen", "Big.lean"), [])[1].stdout.strip()
            finally:
                os.chdir(cwd)
            check("capped: draft.py runs Lean under a cap of 2 GB (memory.max %s)" % said, said == str(2 << 30), said)
    loose = []
    for f in ("prove.sh", "judge.sh", "network-spike/check.sh", "exchange/check.sh", "frames/check.sh"):
        for i, l in enumerate(open(os.path.join(HERE, f)).read().split("\n"), 1):
            if l.lstrip().startswith("#"):
                continue
            for m in re.finditer(r'"\$(LEAN|audit|bin/leanchecker)"( |$)', l):
                if "--version" in l[m.end():m.end() + 10]:
                    continue
                if not re.search(r'(capped(\.sh"?)?( --writes "\$\w+")?|sealed|lean\.sh"? "\$\w+")$', l[:m.start()].rstrip()):     # (lean.sh runs capped.sh --writes)
                    loose.append("%s:%d" % (f, i))
    check("capped: prove.sh, judge.sh and the network, exchange and Frames checks start no Lean uncapped", not loose, ", ".join(loose[:5]))
    # (QUEUE 78) and prove.sh runs every Lean after the library's, the audit and leanchecker only sealed
    text = open(os.path.join(HERE, "prove.sh")).read().split("\n")
    open_ = ["prove.sh:%d" % i for i, l in enumerate(text, 1) if not l.lstrip().startswith("#")
             and re.search(r'capped "\$(LEAN|audit|bin/leanchecker)"', l) and "ProocCore.olean" not in l and "Parse.lean" not in l]
    check("sealed: prove.sh runs every Lean on what a proof is or may be imported by, the audit and leanchecker, sealed (%d places)"
          % sum(1 for l in text if re.search(r'^\s*(sealed_lean|sealed) |; do sealed_lean ', l)), not open_, ", ".join(open_[:5]))
    if os.environ.get("LEAN_CAP") == "none":
        return
    with tempfile.TemporaryDirectory() as d:
        own, other = os.path.join(d, "own"), os.path.join(d, "other")
        os.makedirs(own)
        os.makedirs(other)
        r = subprocess.run(["sh", os.path.join(HERE, "capped.sh"), "--writes", own, "sh", "-c",
                            'echo x > "$0/made" && { echo x > "$1/made" || echo refused; } && { mount -o remount,rw / 2> /dev/null || echo unmounted; }'
                            ' && { unshare -U -r -m mount -o remount,bind,rw "$1" 2> /dev/null || echo still; }'
                            ' && { systemd-run --user --wait touch "$1/made" > /dev/null 2>&1 || echo nobus; }'
                            ' && { [ "$(ls /proc | grep -c "^[0-9]")" -lt 5 ] && echo alone; }'
                            ' && { [ "$(ip -o link 2> /dev/null | grep -vc " lo:")" = 0 ] && echo nonet; }', own, other],
                           capture_output=True, text=True)
        check("sealed: capped.sh --writes DIR writes DIR, not another, cannot mount again (nor in a namespace of its own), reaches no systemd (the review's escape), sees no other process, has no network",
              r.returncode == 0 and r.stdout.split() == ["refused", "unmounted", "still", "nobus", "alone", "nonet"] and os.path.exists(os.path.join(own, "made"))
              and not os.path.exists(os.path.join(other, "made")), (r.stdout + r.stderr)[-300:])


def killed_at(rel):
    """An edit: in the copy, capped.sh's run of a program on `rel` ends by KILL, as the kernel ends one at the cap."""
    def edit(work):
        path = os.path.join(work, "capped.sh")
        text = open(path).read()
        open(path, "w").write(text.replace("\n", '\ncase "$*" in *%s*) kill -KILL $$ ;; esac\n' % rel, 1))
    return edit


def killed_no_verdict():
    """A Lean that is killed (as at its 2 GB cap) gave no verdict (QUEUE 143): prove.sh says it was killed,
    with the kill's status, not "FAIL: a proof does not hold" and exit 1, which a red case waits for and
    took for its failure (seen 2026-12-19: a Lean of Fuse's red case, capped at 24 MB, and the case's
    words were in what prove.sh said); and a red case whose run was killed fails, so keeps no verdict."""
    case = ("the C++ ends the process a blow later, and the Lean of its proof is killed", "Fuse",
            both(replace("model/Fuse.hpp", "if ( blows == 3 ) {", "if ( blows == 4 ) {"), killed_at("proofs/FuseProof.lean")), 1, "FuseProof.lean")
    got, out = prove(case[2], case[1])
    check("killed: prove.sh says of a Lean killed on a proof that it was killed, no verdict, and exits as the kill (exit %d)" % got,
          got == 137 and "KILLED: Lean, on proofs/FuseProof.lean" in out and "no verdict" in out and "FAIL" not in out, out.strip()[-300:])
    held = len(failures)
    with contextlib.redirect_stdout(io.StringIO()) as said:
        red_case(*case)
    failed = failures[held:]
    del failures[held:]
    check("killed: a red case whose Lean was killed fails, as killed: no verdict", len(failed) == 1 and "killed: no verdict" in said.getvalue(),
          said.getvalue().strip()[-300:])


def running_named(word):
    """The processes whose command line has `word`."""
    found = []
    for pid in os.listdir("/proc"):
        try:
            if pid.isdigit() and word.encode() in open("/proc/%s/cmdline" % pid, "rb").read():
                found.append(int(pid))
        except OSError:      # (ended since it was listed)
            pass
    return found


def none_left(word, seconds=10):
    """Whether no process named with `word` is left, within `seconds`; what is left then is killed here."""
    end = time.monotonic() + seconds
    while running_named(word) and time.monotonic() < end:
        time.sleep(0.1)
    left = running_named(word)
    for pid in left:
        try:
            os.kill(pid, 9)
        except OSError:
            pass
    return not left


def draft_leaves_none():
    """draft.py leaves no Lean running (QUEUE 117): a try past its time, and every run when draft.py is
    stopped by TERM, is ended whole. The "Lean" is a script that only waits (a minute, then ends), run
    through lean.sh as each try is: under the cap it is the first process of a namespace of its own, the
    child of the process draft.py started, and outlived that one's end (seen 2026-12-19, real Lean)."""
    with tempfile.TemporaryDirectory() as d:
        fake = os.path.join(d, "lean")
        open(fake, "w").write("#!/bin/sh\ni=0\nwhile [ $i -lt 60 ]; do sleep 1; i=$((i + 1)); done\n")
        os.chmod(fake, 0o755)
        os.makedirs(os.path.join(d, "gen"))     # (a gen/ file, which lean.sh does not hold to the allow-list)
        open(os.path.join(d, "gen", "Waits.lean"), "w").write("\n")
        import draft
        cwd = os.getcwd()
        os.chdir(d)
        try:
            try:
                draft.failing(fake, os.path.join("gen", "Waits.lean"), [], timeout=3)
                timed = False
            except subprocess.TimeoutExpired:
                timed = True
        finally:
            os.chdir(cwd)
        check("draft: a try past its time is ended whole: no process of it is left", timed and none_left(fake), "timed out: %s" % timed)
        # (as main() sets it: TERM is draft.stop; the path in the environment, so that the driver is not named with it)
        prog = ("import os, signal, draft\nsignal.signal(signal.SIGTERM, draft.stop)\n"
                "draft.run_lean(os.environ['FAKE_LEAN'], os.path.join('gen', 'Waits.lean'))\n")
        p = subprocess.Popen([sys.executable, "-c", prog], cwd=d, env=dict(os.environ, PYTHONPATH=HERE, FAKE_LEAN=fake),
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        end = time.monotonic() + 30
        while not running_named(fake) and p.poll() is None and time.monotonic() < end:
            time.sleep(0.1)
        started = bool(running_named(fake))
        p.terminate()
        try:
            code = p.wait(timeout=30)
        except subprocess.TimeoutExpired:
            p.kill()
            code = p.wait()
        check("draft: stopped by TERM while a run of Lean is under way, it ends as by the signal (exit %d) and leaves no process of the run" % code,
              started and code == 128 + 15 and none_left(fake), "started: %s" % started)


def binding_guard(path=os.path.join(HERE, "reader.py")):
    lines = [(i + 1, l) for i, l in enumerate(open(path).read().split("\n")) if any(p.search(l) for p in SPELLED)]
    check("names: reader.py binds no local, parameter or method by its spelling (%d lines do)" % len(lines), not lines,
          "; ".join("%d: %s" % (i, l.strip()[:80]) for i, l in lines[:3]))


def name_hunt():
    """hunt_names.py: claims made to confuse the translation of names and loops, each false, none of
    which may be read and proved (each refused, or what it owes shown false by Lean)."""
    r = subprocess.run([sys.executable, os.path.join(HERE, "hunt_names.py")], capture_output=True, text=True,
                       env=dict(os.environ, LEAN=LEAN, PYTHON=sys.executable))
    check("names: hunt_names.py: %s" % ((r.stdout.strip().splitlines() or ["(no output)"])[-1][len("hunt: "):]),
          r.returncode == 0, (r.stdout + r.stderr)[-600:])


def code_hunt():
    """hunt_code.py: C++ written to confuse the reader's binding of names (namespaces, statics, using-
    declarations, a class of a used class's spelling, fields, nested scopes), each refused or read as
    C++ binds it. No Lean. Seen failing on 88ebf8b's reader."""
    r = subprocess.run([sys.executable, os.path.join(HERE, "hunt_code.py"), "--count", "60"], capture_output=True, text=True,
                       env=dict(os.environ, PYTHON=sys.executable))
    check("names: hunt_code.py: %s" % ((r.stdout.strip().splitlines() or ["(no output)"])[-1][len("hunt_code: "):]),
          r.returncode == 0, (r.stdout + r.stderr)[-600:])


if sys.argv[1:2] == ["--one-case"]:     # (run_cases, under strace: the case named, alone; its result to the file named)
    found = [c for c in red_cases() if c[0] == sys.argv[2]]
    if not found and callable(globals().get(sys.argv[2])):
        found = [(sys.argv[2], globals()[sys.argv[2]])]
    if len(found) != 1:
        sys.exit("test_prooc: --one-case: no one case named %r" % sys.argv[2])
    json.dump(one_case(found[0]), open(sys.argv[3], "w"))
    sys.exit(0)

CASES = []
if os.environ.get("ONLY") == "scope":
    CASES.append(claims_scope_cases)
    RED = []
elif os.environ.get("ONLY") == "allowlist":      # (while working: the allow-list's cases alone)
    CASES.append(allowlist_cases)
    CASES.append(capped_lean)
    CASES.append(killed_no_verdict)
    CASES.append(draft_leaves_none)
    RED = [c for c in RED if "QUEUE 78" in c[0]]
elif os.environ.get("ONLY") == "store":      # (while working: the store's cases alone)
    CASES.append(store_cases)
    RED = []
elif os.environ.get("ONLY") == "replay":      # (while working: the replay's cases alone)
    CASES.append(replay_key_cases)
    CASES.append(cache_mistakes)
    RED = []
elif os.environ.get("ONLY") == "conversions":     # (while working: docs/QUEUE.md item 69's cases alone)
    CASES.append(claims_conversion_cases)
    CASES.append(claims_shake_cases)
    CASES.append(claims_no_drop_cases)
    CASES.append(exchange_claims_cases)
    RED = []
elif os.environ.get("ONLY") == "copy":     # (while working: Strong::copy's cases alone, QUEUE 141; ONLY_LEAN=no: those with none)
    CASES.append(copy_masked)
    RED = [c for c in RED if c[1] in ("bounded_of Inbox", "Holder") and os.environ.get("ONLY_LEAN") != "no"]
elif os.environ.get("ONLY") == "nodrop":     # (while working: docs/QUEUE.md items 70 and 71's cases alone)
    CASES.append(claims_no_drop_cases)
    CASES.append(claims_window_cases)
    CASES.append(reader_no_drop_cases)
    CASES.append(one_walk)
    CASES.append(fable3_walk_reads)
    RED = []
elif os.environ.get("ONLY") == "walk":     # (while working: the one walk, QUEUE 105, 110, 111; ONLY_LEAN=no: those with none)
    CASES.append(one_walk)
    CASES.append(fable3_walk_reads)
    RED = [c for c in RED if c[0].startswith("fable3") and os.environ.get("ONLY_LEAN") != "no"]
elif os.environ.get("ONLY") == "fable":     # (while working: QUEUE items 89 to 95's cases alone)
    CASES.append(fable_reads)
    CASES.append(allowlist_cases)
    RED = [c for c in RED if c[0].startswith(("fable", "review"))]
elif os.environ.get("ONLY") == "fable2":     # (while working: QUEUE items 97 to 102's cases alone; ONLY_LEAN=no: those with none)
    CASES.append(fable2_reads)
    if os.environ.get("ONLY_LEAN") != "no":
        CASES.append(stale_used)
    RED = [c for c in RED if c[0].startswith("fable2") and os.environ.get("ONLY_LEAN") != "no"]
elif os.environ.get("ONLY") == "fable3":     # (QUEUE items 105 to 113 and 92, the Fable review of 2cf947c: their cases alone; ONLY_LEAN=no: those with none)
    CASES.append(held_parses)
    CASES.append(one_walk)
    CASES.append(fable3_walk_reads)
    if os.environ.get("ONLY_LEAN") != "no":
        CASES.append(fable3_stale)
        CASES.append(audit_refuses_a_model_beside_laws)
        CASES.append(fable3_check_sh)
    RED = [c for c in RED if c[0].startswith("fable3") and os.environ.get("ONLY_LEAN") != "no"]
elif os.environ.get("ONLY") == "fable4":     # (QUEUE items 120, 121 and 125 to 128, the Fable review of ba540b1: their cases alone; ONLY_LEAN=no: those with none)
    CASES.append(statement_cases)
    CASES.append(fable4_reads)
    RED = [c for c in RED if c[0].startswith("fable4") and os.environ.get("ONLY_LEAN") != "no"]
elif os.environ.get("ONLY") == "red":     # (a gate's first step: every red case of RED alone, fail-fast; CONTRIBUTING.md)
    pass
elif os.environ.get("ONLY") == "accepted":     # (while working: what a file read may be written with, alone)
    CASES.append(accepted_cases)
    RED = []
elif os.environ.get("ONLY") == "keys":     # (while working: QUEUE item 96's cases, and the judge's order, alone)
    CASES.append(keyed_reads)
    CASES.append(judge_order)
    RED = []
elif os.environ.get("ONLY") == "ingress":     # (while working: the ingress rule's cases alone)
    CASES.append(ingress_cases)
    RED = []
elif sys.argv[1:2] == ["--trees"]:      # (while working: the trees' names, and each stage alone from them)
    CASES.append(tree_names)
    CASES.append(stages_alone)
    CASES.append(refused_as_written)
    RED = []
elif os.environ.get("ONLY") == "keep":     # (while working: others_keep's cases alone)
    CASES.append(others_keep_cases)
    CASES.append(end_as_part_cases)
    RED = []
elif os.environ.get("ONLY") == "q103":     # (while working: QUEUE 103's cases alone; ONLY_LEAN=no: those with none)
    CASES.append(one_end_cases)
    CASES.append(others_keep_cases)
    CASES.append(end_as_part_cases)
    CASES.append(fable2_reads)
    CASES.append(reader_no_drop_cases)
    RED = [c for c in RED if ("F1" in c[0] or "Latch" in c[1]) and os.environ.get("ONLY_LEAN") != "no"]
elif sys.argv[1:2] == ["--frames"]:     # frames/check.sh: the rule's cases alone
    CASES.append(frames_cases)
    RED = []
elif sys.argv[1:2] == ["--narrow"]:   # tools/check.sh --narrow NAME...: every case that needs no Lean, and the red cases of NAME...
    names = set(sys.argv[2:])
    CASES.append(tree_names)
    CASES.append(stages_alone)
    CASES.append(refused_as_written)
    CASES.append(binding_guard)
    CASES.append(laws_from_source)
    CASES.append(refusals)
    CASES.append(fixed_windows)
    CASES.append(terms)
    CASES.append(ciphers)
    CASES.append(frames_cases)
    CASES.append(one_end_cases)
    CASES.append(others_keep_cases)
    CASES.append(end_as_part_cases)
    CASES.append(exchange_claims_cases)
    CASES.append(claims_scope_cases)
    CASES.append(claims_conversion_cases)
    CASES.append(claims_no_drop_cases)
    CASES.append(claims_window_cases)
    CASES.append(reader_no_drop_cases)
    CASES.append(one_walk)
    CASES.append(fable3_walk_reads)
    CASES.append(held_parses)
    CASES.append(fable_reads)
    CASES.append(fable2_reads)
    CASES.append(fable4_reads)
    CASES.append(copy_masked)
    CASES.append(statement_cases)
    CASES.append(accepted_cases)
    CASES.append(mutations_found)
    CASES.append(looping_asks)
    CASES.append(window_asks)
    CASES.append(allowlist_cases)
    if os.environ.get("NARROW_INGRESS"):    # (97 s: only when ingress.py or a sample changed)
        CASES.append(ingress_cases)
    CASES.append(lint_cases)
    CASES.append(lint_cache_cases)
    CASES.append(domain_cases)
    CASES.append(keyed_reads)
    CASES.append(judge_order)
    CASES.append(domains_agree)
    CASES.append(read_alone_by_laws)
    CASES.append(constants_in_abi)
    CASES.append(frames_claims_over_laws)
    CASES.append(check_names_a_unit)
    RED = [c for c in RED if names & set(c[1].split()) or c in MACRO_RED]
elif sys.argv[1:2] == ["--domain"]:   # tools/check.sh DOMAIN...: the red cases of its members (NAME...), and no other case
    names = set(sys.argv[2:])
    RED = [c for c in RED if names & set(c[1].split())]
    if not RED:     # (said, not passed over: a domain may have none yet)
        print("test_prooc: no red case names %s" % " ".join(sorted(names)))
        sys.exit(0)
elif "ONLY" in os.environ:      # (no group above: refused, as CASE is below; it ran every case, silently, and a group mistyped passed as the suite)
    print("test_prooc: cannot start: ONLY: no group is named %r (the groups: each ONLY == \"...\" at the end of prover/test_prooc.py)" % os.environ["ONLY"])
    sys.exit(2)
elif len(sys.argv) > 1:      # only the red cases whose names have one of these words
    unmatched = [w for w in sys.argv[1:] if not any(w in c[0] for c in RED)]
    if unmatched:       # (refused, as CASE is below: with no case named, it ran none and printed PASS)
        print("test_prooc: cannot start: no red case of the %d is named with %s" % (len(RED), ", ".join(repr(w) for w in unmatched)))
        sys.exit(2)
    RED = [c for c in RED if any(w in c[0] for w in sys.argv[1:])]
else:
    CASES.append(tree_names)
    CASES.append(stages_alone)
    CASES.append(refused_as_written)
    CASES.append(binding_guard)
    CASES.append(laws_from_source)
    CASES.append(capped_lean)
    CASES.append(killed_no_verdict)
    CASES.append(draft_leaves_none)
    CASES.append(allowlist_cases)
    CASES.append(reading_reds)
    CASES.append(refusals)
    CASES.append(lean_words)
    CASES.append(fixed_windows)
    CASES.append(terms)
    CASES.append(ciphers)
    CASES.append(frames_cases)
    CASES.append(one_end_cases)
    CASES.append(others_keep_cases)
    CASES.append(end_as_part_cases)
    CASES.append(exchange_claims_cases)
    CASES.append(claims_scope_cases)
    CASES.append(claims_conversion_cases)
    CASES.append(claims_shake_cases)
    CASES.append(claims_no_drop_cases)
    CASES.append(claims_window_cases)
    CASES.append(reader_no_drop_cases)
    CASES.append(one_walk)
    CASES.append(fable3_walk_reads)
    CASES.append(held_parses)
    CASES.append(fable_reads)
    CASES.append(fable2_reads)
    CASES.append(fable4_reads)
    CASES.append(copy_masked)
    CASES.append(statement_cases)
    CASES.append(accepted_cases)
    CASES.append(mutations_found)
    CASES.append(name_hunt)
    CASES.append(code_hunt)
    CASES.append(looping_asks)
    CASES.append(window_asks)
    CASES.append(ingress_cases)
    CASES.append(lint_cases)
    CASES.append(lint_cache_cases)
    CASES.append(domain_cases)
    CASES.append(contract_cache_cases)
    CASES.append(replay_key_cases)
    CASES.append(stale_used)
    CASES.append(fable3_stale)
    CASES.append(audit_refuses_a_model_beside_laws)
    CASES.append(cache_mistakes)
    CASES.append(store_cases)
    CASES.append(fable3_check_sh)
    CASES.append(keyed_reads)
    CASES.append(judge_order)
    CASES.append(domains_agree)
    CASES.append(read_alone_by_laws)
    CASES.append(constants_in_abi)
    CASES.append(frames_claims_over_laws)
    CASES.append(check_names_a_unit)
cases = [(f.__name__, f) for f in CASES] + red_cases()
# CASE="WORD...": of the cases chosen above, only those whose name (as the last lines print it) has one
# of the words; a word in no name is refused, so a name mistyped never passes over nothing. Taken out of
# the environment: a case, and its key (testkeys.py), are the same named alone as in a whole run.
if "CASE" in os.environ:
    words = os.environ.pop("CASE").split()
    unmatched = [w for w in words if not any(w in name for name, _ in cases)]
    if unmatched or not words:
        print("test_prooc: cannot start: CASE: no case of the %d chosen is named with %s"
              % (len(cases), ", ".join(repr(w) for w in unmatched) or "a word (CASE is empty)"))
        sys.exit(2)
    cases = [c for c in cases if any(w in c[0] for w in words)]
sys.exit(run_cases(cases))
