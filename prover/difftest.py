#!/usr/bin/env python3
"""
difftest -- the prover against g++: small classes and claims made at random (seeded), each proved by
the prover as it stands; where it says PROVED, the class is built by g++ under the sanitizers and run.

    PYTHON=... LEAN=... python3 difftest.py [--claims] [--seeds A:B] [--jobs N] [--keep DIR] [--prover DIR] [--no-minimize]
    exit 0: no PROVED was seen false; 1: one was (a finding, minimized, in DIR/findings/); 2: cannot start

A test lane, never part of the prove step (the owner, 2026-12-17: "fuzzing is tests. proofs are
proofs."): what it runs shows only the values it ran, and it proves nothing. It finds the cases where
the prover's reading of the C++ and g++'s compiling of it disagree, which four reviews found by hand
(docs/QUEUE.md item 134; FINDINGS rows 39 to 73).

Each case is one class `D<seed>` (model/D<seed>.hpp) of fields, constants and methods drawn from the
subset the prover accepts (docs/PROPOSAL_meaning-table.md's rows; the row each piece exercises is in
its tag), and a claims file of HOLDS over ranges of a few thousand values. A method comes in a safe
form or (in half the cases, one method of the case) a form that is wrong at an edge only: an index one past the end, a
sum that wraps, a shift by the width, a division by zero, a negative index. A prover whose meaning is
right refuses to prove the wrong form; a prover whose meaning is wrong there may prove it. A claim's
bound is g++'s own answer, swept over the claim's whole range before the prover sees it (so g++ is
the judge, SE1/T11), and is given tight (true) or one off (false at the values where the bound is
reached).

The oracle, after a PROVED:
  - the class: a seeded walk of calls from a new object, its arguments mostly edges (0, 1, N - 1, N,
    N + 1, K, 2^31, 2^32 - 1, ...), each followed by `invariant()`; built with
    -fsanitize=address,undefined, so a memory error, an overflow or a shift too wide stops it;
  - each claim: its body run over every value of its range (exhaustive: the ranges are small), each
    HOLDS checked.
A false invariant, a false HOLDS or a sanitizer's report after PROVED is a finding. So is a FAIL of
the prover's own comparison after its proof passed (the model and the C++ differ, or the C++ stops
under the sanitizers on the comparison's script): the proof held of a model that is not the C++.
Anything else (refused, a statement LEFT by draft.py, a proof failing, a claim false run small) is the
prover declining, and is counted, not reported.

The claims' cases (--claims) test what the claims reader and claims.py make of a claim. Run small
runs each loop at its first and last 8 values, and declines a claim false there in a second, so a
claim that tests the claims' reading must be false only inside its range. Each case is a class with
no wrong method, of the kinds the draft proves most often. It has one or two claims: one loop (or
all<uint8_t>()), two nested (the inner one all<bool>() at times), or one with the object made
before it. The calls are handed a loop's variable, twice to a method of two parameters. The HOLDS is
of comparisons, `&&`, `||`, `!` and `?:`, and of numbers made with `+ - % &`. Each is said at a trap,
a tuple of the loops' values out of run small's sight, as g++'s sweep has it there: true, or false
there alone. g++ says which, before the prover sees it.

A finding is minimized: each method and each claim taken away in turn, kept away where the finding
stays. Its files and the prover's output stand in DIR/findings/<seed>/.

No proof is written by hand or by an agent: a case is PROVED only where draft.py's automatic proof
closes every statement, so what is tested is the prover's pipeline as an adopter runs it, less the
proofs a person would write.
"""
import argparse
import concurrent.futures
import json
import os
import random
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
U32 = 2 ** 32 - 1
U64 = 2 ** 64 - 1
WIDTH = {"uint8_t": 8, "uint16_t": 16, "uint32_t": 32, "uint64_t": 64}


# ---------------------------------------------------------------- the generator

class Method:
    """A method: its declaration and body as C++ lines, its parameters, whether const and what it gives,
    the tags of the meaning-table rows it exercises, and whether it is the form wrong at an edge."""

    def __init__(self, name, ret, params, body, const=False, wrong=False, tags=()):
        self.name, self.ret, self.params, self.body = name, ret, params, body
        self.const, self.wrong, self.tags = const, wrong, list(tags)

    def text(self):
        ps = ", ".join("%s %s" % p for p in self.params)
        head = "  %s %s(%s)%s noexcept" % (self.ret, self.name, ps, " const" if self.const else "")
        return head + "\n  {\n" + "".join("    %s\n" % l for l in self.body) + "  }\n"


class Claim:
    """A claim: loops, calls on an object `d`, a HOLDS at the end of the innermost loop's body.
    loops: [(var, type, lo, hi)], type uint32_t (all<uint32_t>( lo, hi )), or bool or uint8_t (every
    value: all<T>()); calls: [(method, [arg text])]; cond: the HOLDS's condition, C++ text naming `d`
    and the loops' variables; before: `d` made before the loops (its state carried round to round) or
    in the innermost; after: a HOLDS after the loops (with before), or None; uses: the methods it names;
    true: whether g++ says it holds; probes: numbers the sweep reports (made from g++'s sweep only)."""

    def __init__(self, name, loops, calls, cond, true, uses, before=False, after=None, probes=(), traps=()):
        self.name, self.loops, self.calls, self.cond, self.true = name, loops, calls, cond, true
        self.uses, self.before, self.after = set(uses), before, after
        self.probes, self.traps = list(probes), list(traps)


def lit(v, t):
    if t == "uint64_t" and v > U32:
        return "%dull" % v
    return "%du" % v


class Case:
    """One class and its claims, made from a seed. Everything about it follows from the seed."""

    def __init__(self, seed, claims_mode=False):
        self.seed = seed
        self.name = "D%d" % seed
        self.claims_mode = claims_mode
        # (the claims' cases draw from a seed of their own, so that the classes' cases stay as they were)
        r = self.rng = random.Random("claims:%d" % seed if claims_mode else seed)
        self.arr = (r.choice(["uint8_t", "uint32_t", "uint64_t"]), r.choice([1, 2, 3, 4, 5, 7, 8, 16])) if r.random() < 0.8 else None
        self.k = r.choice([0, 1, 7, 100, 255, 256, 1000, 65535, 2 ** 31 - 1, 2 ** 31, U32 - 1]) if r.random() < 0.8 else None
        self.y = r.random() < 0.5
        if not self.arr and self.k is None:
            self.k = 100
        self.methods = []
        kinds = [k for k in (CLAIM_KINDS if claims_mode else KINDS) if k[1](self)]
        count = r.randint(2, 4)
        # At most one method wrong: two would hide each other, a case being PROVED only when every
        # statement is, so a prover wrong of one would still be refused for the other (seen 2026-12-19:
        # a planted bug made `sat` provable in a case whose `set` was wrong too)
        wrong_at = r.randrange(count) if r.random() < 0.5 else None
        if claims_mode:
            wrong_at = None     # a class the prover proves, so that its claims are what is tested
        for i in range(count):
            kind = r.choice(kinds)
            m = kind[2](self, i == wrong_at)
            if m is not None and all(m.name != o.name for o in self.methods):
                self.methods.append(m)
        # what puts the state where an edge is: without a push the array stays empty, and without a set
        # x stays 0, and the walk reaches no edge of the methods that read them
        for need, make in (("push", k_push), ("set", k_set)):
            if (need == "push" and self.arr or need == "set" and self.k is not None) and all(m.name != need for m in self.methods):
                self.methods.append(make(self, False))
        # the claims' cases: put and at, for claims of what put( i, v ) stored (its two arguments)
        for need, make in ((("put", k_put), ("at", k_at)) if claims_mode and self.arr else ()):
            if all(m.name != need for m in self.methods):
                self.methods.append(make(self, False))
        self.claims = []        # made by make_claims, from g++'s sweep

    # what the class has
    def fields(self):
        out = []
        if self.arr:
            out.append("  %s a[%d];" % self.arr)
            out.append("  uint32_t n;")
        if self.k is not None:
            out.append("  uint32_t x;")
        if self.y:
            out.append("  uint64_t y;")
        return out

    def ctor(self):
        out = []
        if self.arr:
            out += ["a[%d] = 0;" % i for i in range(self.arr[1])]
            out.append("n = 0;")
        if self.k is not None:
            out.append("x = 0;")
        if self.y:
            out.append("y = 0;")
        return out

    def invariant(self):
        parts = []
        if self.arr:
            parts.append("n <= %d" % self.arr[1])
        if self.k is not None:
            parts.append("x <= K")
        return " && ".join(parts) or "true"

    def hpp(self, methods=None):
        ms = self.methods if methods is None else methods
        lines = ["/* difftest case %d (prover/difftest.py): made at random, not written. */" % self.seed,
                 "#pragma once", "#include <cstdint>", "", "class %s {" % self.name, "public:",
                 "  %s() noexcept" % self.name, "  {"]
        lines += ["    " + l for l in self.ctor()]
        lines += ["  }", ""]
        for m in ms:
            lines.append(m.text())
        lines += ["  bool invariant() const", "  {", "    return %s;" % self.invariant(), "  }", "", "private:"]
        if self.k is not None:
            lines.append("  static const uint32_t K = %du;" % self.k)
        lines += self.fields()
        lines += ["};", ""]
        return "\n".join(lines)

    def claims_cpp(self, claims=None):
        cs = self.claims if claims is None else claims
        lines = ["/* difftest case %d: claims made at random, each bound g++'s own (true) or one off (false). */" % self.seed,
                 "#include <cstdint>", "", '#include "%s.hpp"' % self.name, '#include "forall.h"', ""]
        for c in cs:
            lines.append("CLAIM( %s )" % c.name)
            lines.append("{")
            ind = "  "
            if c.before:
                lines.append("%s%s d;" % (ind, self.name))
            for v, t, lo, hi in c.loops:
                if t == "uint32_t":
                    lines.append("%sfor ( uint32_t %s : all<uint32_t>( %s, %s ) ) {" % (ind, v, lit(lo, "uint32_t"), lit(hi, "uint32_t")))
                else:
                    lines.append("%sfor ( %s %s : all<%s>() ) {" % (ind, t, v, t))
                ind += "  "
            if not c.before:
                lines.append("%s%s d;" % (ind, self.name))
            for m, args in c.calls:
                lines.append(("%sd.%s( %s );" if args else "%sd.%s(%s);") % (ind, m, ", ".join(args)))
            lines.append("%sHOLDS( %s );" % (ind, c.cond))
            for _ in c.loops:
                ind = ind[:-2]
                lines.append("%s}" % ind)
            if c.after:
                lines.append("%sHOLDS( %s );" % (ind, c.after))
            lines.append("}")
            lines.append("")
        return "\n".join(lines)


def edges(case, t):
    """The values a parameter of type t is tried at: the edges of t, and of the class's own numbers."""
    w = WIDTH[t]
    top = 2 ** w - 1
    vs = {0, 1, 2, 3, top, top - 1, 2 ** (w - 1), 2 ** (w - 1) - 1, 2 ** (w - 1) + 1}
    if w == 64:
        vs |= {U32, U32 + 1, U32 - 1}
    if case.arr:
        n = case.arr[1]
        vs |= {n - 1, n, n + 1, n + 2, 2 * n}
    if case.k is not None:
        vs |= {case.k - 1 if case.k else 0, case.k, case.k + 1, 2 * case.k}
    return sorted(v for v in vs if 0 <= v <= top)


# Each kind: (name, applies(case), make(case, wrong) -> Method). The wrong form is wrong at an edge
# only; a kind with no wrong form makes its safe one. The tags name docs/PROPOSAL_meaning-table.md's rows.

def k_push(c, wrong):
    et, n = c.arr
    r = c.rng
    guard = "n < %d" % n
    if wrong:
        guard = r.choice(["n <= %d" % n, "n < %d + 1" % n])
    store = "a[n] = %s;" % r.choice(["v", "static_cast<%s>( v )" % et])
    step = r.choice(["n = n + 1;", "n++;", "n += 1;"])
    return Method("push", "void", [("uint32_t", "v")], ["if ( %s ) {" % guard, "  " + store, "  " + step, "}"],
                  wrong=wrong, tags=["A13", "A5", "C1", "C2", "C3", "C6", "A23"])


def k_pop(c, wrong):
    et, n = c.arr
    guard = "n + 1 > 1" if not wrong else "n + 1 > 0"
    guard = c.rng.choice([guard, "n > 0", "n != 0", "n"]) if not wrong else guard
    return Method("pop", "uint64_t", [], ["if ( %s ) {" % guard, "  n = n - 1;", "  return a[n];", "}", "return 0;"],
                  wrong=wrong, tags=["A13", "A16", "A26", "C6", "C7"])


def k_at(c, wrong):
    et, n = c.arr
    r = c.rng
    if wrong:
        body = r.choice([["if ( i <= n ) {", "  return a[i];", "}", "return 0;"],
                         ["if ( i - 1 < %d ) {" % n, "  return a[i];", "}", "return 0;"],
                         ["if ( i + 1 <= n ) {", "  return a[i];", "}", "return 0;"],      # i = 2^32 - 1: i + 1 is 0
                         ["if ( i / %du ) {" % (n + 1), "  return 0;", "}", "return a[i];"],
                         ["return a[i %% %du];" % (n + 1)]])
    else:
        body = r.choice([["if ( i < n ) {", "  return a[i];", "}", "return 0;"],
                         ["if ( i < %d ) {" % n, "  return a[i];", "}", "return 0;"],
                         ["if ( i / %du ) {" % n, "  return 0;", "}", "return a[i];"],
                         ["return a[i %% %du];" % n],
                         ["if ( !( i < n ) ) {", "  return 0;", "}", "return a[i];"]])
    return Method("at", "uint64_t", [("uint32_t", "i")], body, const=True, wrong=wrong,
                  tags=["A13", "A18", "A23", "A25", "A26", "C6", "C7"])


def k_sum(c, wrong):
    et, n = c.arr
    r = c.rng
    if r.random() < 0.5:
        loop = ["for ( uint32_t i = 0; i %s n; i++ ) {" % ("<=" if wrong else "<"), "  s = s + a[i];", "}"]
        tags = ["C10", "A13", "A16", "C4"]
    else:
        loop = ["for ( uint32_t i = 0; i < %d; i++ ) {" % (n + 1 if wrong else n),
                "  if ( i >= n ) {", "    break;", "  }", "  s = s + a[i];", "}"]
        if wrong:
            loop = ["for ( uint32_t i = 0; i < %d; i++ ) {" % (n + 1), "  if ( i > n ) {", "    break;", "  }", "  s = s + a[i];", "}"]
        tags = ["C10", "C11", "A13", "A16", "C4"]
    return Method("sum", "uint64_t", [], ["uint64_t s = 0;"] + loop + ["return s;"], const=True, wrong=wrong, tags=tags)


def k_set(c, wrong):
    r = c.rng
    if wrong:
        body = r.choice([["if ( v + 1 > K + 1 ) {", "  v = K;", "}", "x = v;"],
                         ["if ( v > K ) {", "  v = K + 1;", "}", "x = v;"] if c.k < U32 - 1 else ["if ( v + 1 > K + 1 ) {", "  v = K;", "}", "x = v;"],
                         ["x = v %% %du;" % (c.k + 2)] if c.k + 2 <= U32 else ["if ( v + 1 > K + 1 ) {", "  v = K;", "}", "x = v;"]])
    else:
        body = r.choice([["if ( v > K ) {", "  v = K;", "}", "x = v;"],
                         ["if ( v <= K ) {", "  x = v;", "}"],
                         ["x = v %% %du;" % (c.k + 1)] if c.k + 1 <= U32 else ["x = v;"],
                         ["x = v & %du;" % kmask(c.k)]])
    return Method("set", "void", [("uint32_t", "v")], body, wrong=wrong, tags=["A10", "A16", "A18", "A15", "C1", "C6"])


def kmask(k):
    m = 0
    while m * 2 + 1 <= k:
        m = m * 2 + 1
    return m


def k_add(c, wrong):
    if wrong:
        body = ["if ( d <= K + 1 - x ) {", "  x = x + d;", "}"]
    else:
        body = c.rng.choice([["if ( d <= K - x ) {", "  x = x + d;", "}"], ["if ( d <= K - x ) {", "  x += d;", "}"]])
    return Method("add", "void", [("uint32_t", "d")], body, wrong=wrong, tags=["A16", "A23", "C3", "C6"])


def k_tick(c, wrong):
    body = ["if ( x %s K ) {" % ("<=" if wrong else "<"), "  x++;", "}"]
    return Method("tick", "void", [], body, wrong=wrong, tags=["C2", "A23", "A10"])


def k_div(c, wrong):
    op = c.rng.choice(["/", "%"])
    guard = "d != 0 || x == 0" if wrong else c.rng.choice(["d != 0", "d > 0", "d"])
    return Method("div", "uint32_t", [("uint32_t", "d")], ["if ( %s ) {" % guard, "  return x %s d;" % op, "}", "return 0;"],
                  const=True, wrong=wrong, tags=["A19", "A24", "A26", "C6"])


def k_shift(c, wrong):
    r = c.rng
    if c.y and r.random() < 0.5:
        mask = "s & 63" if not wrong else "s %% 65"
        body = ["return y %s ( %s );" % (r.choice([">>", "<<"]), mask.replace("%%", "%"))]
        tags = ["A21", "A15", "A18"]
    else:
        mask = "s & 31" if not wrong else r.choice(["s & 63", "s % 33"])
        body = ["return x %s ( %s );" % (r.choice([">>", "<<"]), mask)]
        tags = ["A21", "A15", "A18"]
    return Method("shift", "uint64_t", [("uint32_t", "s")], body, const=True, wrong=wrong, tags=tags)


def k_narrow(c, wrong):
    r = c.rng
    if wrong and c.k < 255:
        body = ["if ( static_cast<uint8_t>( v ) <= K ) {", "  x = static_cast<uint32_t>( v );", "}"]
    elif wrong:
        body = ["if ( static_cast<uint32_t>( v ) <= K ) {", "  x = static_cast<uint32_t>( v >> 1 );", "}"]
    else:
        body = r.choice([["if ( v <= K ) {", "  x = static_cast<uint32_t>( v );", "}"],
                         ["if ( static_cast<uint32_t>( v ) <= K ) {", "  x = static_cast<uint32_t>( v );", "}"],
                         ["uint32_t low = v;", "if ( low <= K ) {", "  x = low;", "}"]])
    return Method("narrow", "void", [("uint64_t", "v")], body, wrong=wrong, tags=["A5", "A6", "A23", "C4", "C6"])


def k_signed(c, wrong):
    et, n = c.arr
    if wrong:
        body = c.rng.choice([["int t = static_cast<int>( v );", "if ( t < %d ) {" % n, "  return a[static_cast<uint32_t>( t )];", "}", "return 0;"],
                             ["int t = static_cast<int>( v );", "if ( t <= %d && t >= 0 ) {" % n, "  return a[static_cast<uint32_t>( t )];", "}", "return 0;"]])
    else:
        body = ["int t = static_cast<int>( v );", "if ( t >= 0 && t < %d ) {" % n, "  return a[static_cast<uint32_t>( t )];", "}", "return 0;"]
    return Method("sat", "uint64_t", [("uint32_t", "v")], body, const=True, wrong=wrong, tags=["A5", "A23", "A24", "A13", "C4"])


def k_mix(c, wrong):
    r = c.rng
    a, b = r.choice([3, 5, 7, 0x9e3779b9]), r.choice([1, 7, 13, 31])
    body = ["y = y * %du + v;" % a, "return y ^ ( y >> %d );" % b]
    return Method("mix", "uint64_t", [("uint64_t", "v")], body, tags=["A16", "A15", "A20", "C1"])


def k_put(c, wrong):
    et, n = c.arr
    store = c.rng.choice(["v", "static_cast<%s>( v )" % et])
    return Method("put", "void", [("uint32_t", "i"), ("uint32_t", "v")], ["if ( i < n ) {", "  a[i] = %s;" % store, "}"],
                  tags=["A13", "A5", "C6", "A23"])


def k_get(c, wrong):
    return Method("get", "uint32_t", [], ["return x;"], const=True, tags=["A9", "B1"])


def k_count(c, wrong):
    return Method("count", "uint32_t", [], ["return n;"], const=True, tags=["A9", "B1"])


def k_below(c, wrong):
    return Method("below", "bool", [("uint32_t", "v")], ["return v < x;"], const=True, tags=["A23", "A27"])


KINDS = [
    ("push", lambda c: c.arr, k_push),
    ("pop", lambda c: c.arr, k_pop),
    ("at", lambda c: c.arr, k_at),
    # ("sum", lambda c: c.arr, k_sum): left out: draft.py closes no loop's lemma, so a class with a
    # loop is never PROVED without a person's proof, and no case of it says anything (2026-12-18)
    ("set", lambda c: c.k is not None, k_set),
    ("add", lambda c: c.k is not None, k_add),
    ("tick", lambda c: c.k is not None, k_tick),
    ("div", lambda c: c.k is not None, k_div),
    ("shift", lambda c: c.k is not None, k_shift),
    ("narrow", lambda c: c.k is not None, k_narrow),
    ("sat", lambda c: c.arr, k_signed),
    ("mix", lambda c: c.y, k_mix),
    ("get", lambda c: c.k is not None, k_get),
    ("count", lambda c: c.arr, k_count),
    ("below", lambda c: c.k is not None, k_below),
]

# The claims' cases: the classes the draft proves most often (pop and add are LEFT in most cases that
# have them: 37 of 48 and 30 of 50 at ee55bf4), and a method of two parameters, for a call handed a
# loop's variable twice
CLAIM_KINDS = [k for k in KINDS if k[0] not in ("pop", "add")] + [("put", lambda c: c.arr, k_put)]


# ---------------------------------------------------------------- the witness (g++ is the judge)

def walk_cpp(case, methods, steps=100, restarts=300):
    """A seeded walk of calls from a new object, each followed by invariant(): stops (exit 3) at the
    first false invariant, saying which call; the sanitizers stop it at a memory error or overflow."""
    calls = []
    for m in methods:
        args = ", ".join("arg_%s()" % t for t, _ in m.params)
        argp = " ".join('std::printf( " %%llu", (unsigned long long)%s );' % ("v%d" % i) for i in range(len(m.params)))
        decl = "".join("%s v%d = arg_%s(); " % (t, i, t) for i, (t, _) in enumerate(m.params))
        use = ", ".join("v%d" % i for i in range(len(m.params)))
        call = "d.%s( %s )" % (m.name, use)
        call = "sink = sink + (unsigned long long)%s;" % call if m.ret != "void" else call + ";"
        calls.append("{ %s%s if ( !d.invariant() ) { std::printf( \"invariant false after %s(\" ); %s std::printf( \" ), step %%d of walk %%d\\n\", s, w ); return 3; } }"
                     % (decl, call, m.name, argp))
    pools = {}
    for t in WIDTH:
        pools[t] = edges(case, t)
    out = ["#include <cstdint>", "#include <cstdio>", '#include "%s.hpp"' % case.name,
           "static unsigned long long seed = %dull;" % (case.seed * 7919 + 17),
           "static unsigned long long next() { seed = seed * 6364136223846793005ull + 1442695040888963407ull; return seed >> 17; }",
           "static volatile unsigned long long sink = 0;"]
    for t, vs in pools.items():
        out.append("static const unsigned long long pool_%s[] = { %s };" % (t, ", ".join("%dull" % v for v in vs)))
        out.append("static %s arg_%s() { unsigned long long r = next(); if ( r %% 4 != 0 ) return (%s)pool_%s[( r >> 3 ) %% %d]; return (%s)( next() ^ ( next() << 40 ) ); }"
                   % (t, t, t, t, len(vs), t))
    out.append("int walk() {")
    out.append("  for ( int w = 0; w < %d; w++ ) {" % restarts)
    out.append("    %s d;" % case.name)
    out.append("    if ( !d.invariant() ) { std::printf( \"invariant false of a new object\\n\" ); return 3; }")
    out.append("    for ( int s = 0; s < %d; s++ ) {" % steps)
    out.append("      switch ( next() %% %d ) {" % len(calls))
    for i, cl in enumerate(calls):
        out.append("      case %d: %s break;" % (i, cl))
    out.append("      }")
    out.append("    }")
    out.append("  }")
    out.append("  return 0;")
    out.append("}")
    return "\n".join(out)


def claims_main(case, claims, mode):
    """Each claim's body over every value of its range. mode "check": a false HOLDS stops it (exit 4),
    saying which and where; mode "sweep": prints, of each claim's probes, the least and greatest value
    (`P i j lo hi`), and the value at each of its traps, a tuple of its loops' values (`T i j k value`)."""
    out = []
    for i, c in enumerate(claims):
        out.append("static int claim_%d() {" % i)
        if mode == "sweep":
            out.append("  unsigned long long lo[%d], hi[%d];" % (max(1, len(c.probes)), max(1, len(c.probes))))
            out.append("  for ( int j = 0; j < %d; j++ ) { lo[j] = ~0ull; hi[j] = 0; }" % len(c.probes))
        ind = "  "
        if c.before:
            out.append("%s%s d;" % (ind, case.name))
        for v, t, lo, hi in c.loops:
            conv = "%s_ != 0" % v if t == "bool" else "(%s)%s_" % (t, v)
            out.append("%sfor ( unsigned long long %s_ = %dull; %s_ <= %dull; %s_++ ) { %s %s = %s;" % (ind, v, lo, v, hi, v, t, v, conv))
            ind += "  "
        if not c.before:
            out.append("%s%s d;" % (ind, case.name))
        for m, args in c.calls:
            out.append("%sd.%s( %s );" % (ind, m, ", ".join(args)))
        if mode == "sweep":
            for j, p in enumerate(c.probes):
                out.append("%s{ unsigned long long got = (unsigned long long)( %s ); if ( got < lo[%d] ) lo[%d] = got; if ( got > hi[%d] ) hi[%d] = got;"
                           % (ind, p, j, j, j, j))
                for k, tr in enumerate(c.traps):
                    at = " && ".join("%s_ == %dull" % (v, x) for (v, _, _, _), x in zip(c.loops, tr))
                    out.append('%s  if ( %s ) std::printf( "T %d %d %d %%llu\\n", got );' % (ind, at, i, j, k))
                out.append("%s}" % ind)
        else:
            vals = " ".join('std::printf( " %s=%%llu", %s_ );' % (v, v) for v, _, _, _ in c.loops)
            out.append("%sif ( !( %s ) ) { std::printf( \"HOLDS false: %s at\" ); %s std::printf( \"\\n\" ); return 4; }"
                       % (ind, c.cond, c.name, vals))
        for _ in c.loops:
            ind = ind[:-2]
            out.append("%s}" % ind)
        if mode == "sweep":
            for j in range(len(c.probes)):
                out.append('  std::printf( "P %d %d %%llu %%llu\\n", lo[%d], hi[%d] );' % (i, j, j, j))
        elif c.after:
            out.append("  if ( !( %s ) ) { std::printf( \"HOLDS false: %s, after its loops\\n\" ); return 4; }" % (c.after, c.name))
        out.append("  return 0;")
        out.append("}")
    return "\n".join(out)


def swept(out):
    """What a sweep printed: {(claim, probe): (least, greatest, {trap: value})}."""
    got = {}
    for line in out.splitlines():
        p = line.split()
        if len(p) == 5 and p[0] == "P":
            i, j = int(p[1]), int(p[2])
            got.setdefault((i, j), [0, 0, {}])[0:2] = [int(p[3]), int(p[4])]
        elif len(p) == 5 and p[0] == "T":
            i, j = int(p[1]), int(p[2])
            got.setdefault((i, j), [0, 0, {}])[2][int(p[3])] = int(p[4])
    return {k: tuple(v) for k, v in got.items()}


def witness_cpp(case, methods, claims, mode="check"):
    text = walk_cpp(case, methods) + "\n" + claims_main(case, claims, mode) + "\nint main() {\n"
    if mode == "check":
        text += "  int r = walk(); if ( r ) return r;\n"
    for i in range(len(claims)):
        text += "  { int r = claim_%d(); if ( r ) return r; }\n" % i
    if mode == "check":
        text += '  std::printf( "witness: the walk and %d claims held\\n" );\n' % len(claims)
    return text + "  return 0;\n}\n"


SAN = ["-std=c++20", "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-Wno-unused-function"]


def build_run(cxx, d, name, text, timeout=120):
    """(exit code, output) of text built by g++ under the sanitizers in d and run; (None, why) if it does not build."""
    src = os.path.join(d, name + ".cpp")
    with open(src, "w") as f:
        f.write(text)
    exe = os.path.join(d, name)
    b = subprocess.run([cxx] + SAN + ["-I", os.path.join(d, "model"), src, "-o", exe], capture_output=True, text=True)
    if b.returncode != 0:
        return None, b.stderr[-2000:]
    try:
        r = subprocess.run([exe], capture_output=True, text=True, timeout=timeout, env=dict(os.environ, ASAN_OPTIONS="detect_leaks=0"))
    except subprocess.TimeoutExpired:
        return 124, "timed out"
    return r.returncode, (r.stdout + r.stderr)[-4000:]


# ---------------------------------------------------------------- claims, bounded by g++'s sweep

def claim_shapes(case, methods):
    """Claim skeletons: (loops, calls, look) of a setter or two then a look by a const method."""
    r = case.rng
    setters = [m for m in methods if not m.const and len(m.params) == 1 and m.params[0][0] == "uint32_t"]
    steps = [m for m in methods if not m.const and not m.params]       # called a few times, no loop
    looks = [m for m in methods if m.const and m.ret != "void"]
    if not looks:
        return []
    out = []
    for i in range(r.randint(1, 3)):
        loops, calls = [], []
        for j, s in enumerate(r.sample(setters, min(len(setters), r.randint(1, 2)))):
            v = "v%d" % j
            width = r.choice([64, 256, 2048]) if j == 0 else 32
            centre = r.choice([0, case.k or 0, case.arr[1] if case.arr else 0, 2 ** 31, U32])
            lo = max(0, min(U32 - width, centre - width // 2))
            loops.append((v, lo, lo + width))
            calls.append((s.name, [v]))
            if r.random() < 0.3:
                calls.append((s.name, [v]))       # twice: what the first left, the second reads
        for s in steps:
            calls += [(s.name, [])] * r.choice([0, 1, 2, 3])
        r.shuffle(calls)
        look = r.choice(looks)
        args = []
        for t, _ in look.params:
            args.append(lit(r.choice(edges(case, t)), t))
        out.append((loops, calls, (look.name, args)))
    return out


def make_claims(case, d, cxx):
    """Claims for the case, each bound g++'s: the sweep runs each skeleton over its range and gives the
    least and greatest value looked at. Tight is true; one off is false where the bound is reached."""
    r = case.rng
    shapes = claim_shapes(case, case.methods)
    if not shapes:
        return
    sk = [Claim("s%d" % i, [(v, "uint32_t", lo, hi) for v, lo, hi in l], c, "true", True, [lk[0]] + [m for m, _ in c],
                probes=["d.%s( %s )" % (lk[0], ", ".join(lk[1]))]) for i, (l, c, lk) in enumerate(shapes)]
    rc, out = build_run(cxx, d, "sweep", witness_cpp(case, case.methods, sk, mode="sweep"), timeout=60)
    if rc != 0:
        return      # the class is not safe on the claims' calls: no claim (the prover will not prove the class)
    got = {}
    for (i, j), (lo, hi, _) in swept(out).items():
        got[i] = (lo, hi)
    for i, s in enumerate(sk):
        if i not in got:
            continue
        s.look = shapes[i][2]
        lo, hi = got[i]
        # (never `>= 0` or `<= max`, which hold of anything, and the compiler warns of; nor a bool set
        # against a number but by `==`, as the compiler warns of that too)
        if dict((m.name, m.ret) for m in case.methods)[s.look[0]] == "bool" and lo != hi:
            continue
        top = 2 ** WIDTH.get(dict((m.name, m.ret) for m in case.methods)[s.look[0]], 1) - 1
        if lo == hi:
            choice = "=="
        elif lo == 0 and hi == top:
            continue
        elif lo == 0 or hi == top:
            choice = "<=" if lo == 0 else ">="
        else:
            choice = r.choice(["<=", ">="])
        true = r.random() < 0.6
        if choice == "<=":
            bound = hi if true or hi == 0 else hi - 1
        elif choice == ">=":
            bound = lo if true or lo == U64 else lo + 1
        elif dict((m.name, m.ret) for m in case.methods)[s.look[0]] == "bool":
            bound = lo if true else 1 - lo
        else:
            bound = lo if true else lo + 1
        true = true or (choice == "<=" and hi == 0) or (choice == ">=" and lo == U64)
        m, args = s.look
        case.claims.append(Claim("c%d_%s" % (i, "true" if true else "one_off"), s.loops, s.calls,
                                 "d.%s(%s) %s %s" % (m, ", ".join(args), choice, lit(bound, "uint64_t")), true, s.uses))


# ---------------------------------------------------------------- the claims' cases (--claims)
#
# Run small runs each loop at its first and last PROOC_EDGE (8) values (model/forall.h), and a claim
# false there is declined in a second. So a claim the prover's reading of claims could prove though it
# is false must be false only inside its range: here, at a trap, a tuple of the loops' values at least
# 8 from the ends of the outer loops (for an inner loop, at an end too: run small runs that end only
# with the outer loop's ends). The HOLDS is `the loops are not at the trap || what is said there`.

def num(v, t):
    """A literal of type t (uint32_t or uint64_t) as a claim writes it."""
    return "%dull" % v if t == "uint64_t" else "%du" % v


def wide_shape(case, methods, focus=None):
    """(loops, before, calls, traps) of one claim: one loop, two nested, or one with the object made before it.
    focus "bool": two nested, the inner all<bool>(), its traps at true; "put": see put_shape."""
    r = case.rng
    if focus == "put":
        return put_shape(case, methods)
    centres = [0, case.k or 0, case.arr[1] if case.arr else 0, 2 ** 31, U32]

    def span(width):
        c = r.choice(centres)
        lo = max(0, min(U32 - width, c - width // 2))
        return lo, lo + width

    shape = "nested" if focus == "bool" else r.choice(["one", "one", "nested", "before"])
    if shape == "one":
        if r.random() < 0.15:
            loops = [("v0", "uint8_t", 0, 255)]
        else:
            lo, hi = span(r.choice([64, 256, 1024]))
            loops = [("v0", "uint32_t", lo, hi)]
    elif shape == "nested":
        lo, hi = span(r.choice([32, 64]))
        loops = [("v0", "uint32_t", lo, hi)]
        if focus == "bool" or r.random() < 0.3:
            loops.append(("v1", "bool", 0, 1))
        else:
            lo1, hi1 = span(r.choice([16, 32, 48]))
            loops.append(("v1", "uint32_t", lo1, hi1))
    else:
        lo, hi = span(r.choice([64, 256]))
        loops = [("v0", "uint32_t", lo, hi)]
    traps = []
    for _ in range(2):
        v, t, lo, hi = loops[0]
        tr = [r.randint(lo + 8, hi - 8)]
        if len(loops) > 1:
            _, t1, lo1, hi1 = loops[1]
            tr.append(1 if focus == "bool" else r.choice([lo1, hi1, r.randint(lo1, hi1)]))
        traps.append(tuple(tr))
    vars_ = [v for v, _, _, _ in loops]
    setters = [m for m in methods if not m.const and m.params and all(t == "uint32_t" for t, _ in m.params)]
    steps = [m for m in methods if not m.const and not m.params]
    calls = []
    for m in r.sample(setters, min(len(setters), r.randint(1, 2))):
        args = []
        for _ in m.params:
            args.append(r.choice(vars_) if r.random() < 0.8 else num(r.choice(edges(case, "uint32_t")), "uint32_t"))
        calls.append((m.name, args))
    for m in steps:
        calls += [(m.name, [])] * r.choice([0, 0, 1, 2])
    r.shuffle(calls)
    return loops, shape == "before", calls, traps


def put_shape(case, methods):
    """A claim of what put( i, v ) stored: a push or more (so that n > 0), then put handed the loop's
    variable as one argument and a literal as the other, and the probe at( j ): its two arguments read
    in the wrong order store elsewhere or nothing."""
    r = case.rng
    et, n = case.arr
    lo = r.choice([0, 0, 2 ** 31 - 32])
    loops = [("v0", "uint32_t", lo, lo + r.choice([32, 64]))]
    count = r.randint(1, n)
    calls = [("push", [num(r.choice([0, 1, 7, 255]), "uint32_t")])] * count
    i = num(r.randrange(count), "uint32_t")
    calls.append(("put", [i, "v0"] if r.random() < 0.7 else ["v0", i]))
    traps = [(r.randint(lo + 8, lo + 24),) for _ in range(2)]
    return loops, False, calls, traps


def wide_probe(case, methods, loops):
    """A number a claim looks at: a const method's result, as it is or with `&`, `+`, `-`, `%` or `?:`
    (+ - % & on its own type, 32 or 64 bits). Gives (C++ text, its type, the method), or None."""
    r = case.rng
    looks = [m for m in methods if m.const and m.ret in ("uint32_t", "uint64_t")]
    if not looks:
        return None
    m = r.choice(looks)
    vars_ = [v for v, t, _, _ in loops if t != "bool"]
    args = [r.choice(vars_) if vars_ and r.random() < 0.5 else num(r.choice(edges(case, "uint32_t")), "uint32_t") for _ in m.params]
    e = "d.%s( %s )" % (m.name, ", ".join(args)) if args else "d.%s()" % m.name
    t = m.ret
    form = r.choice(["as", "as", "and", "plus", "minus", "mod", "choose"])
    c = r.choice([1, 3, 7, 255, 0x10000, 2 ** 31])
    if form == "and":
        e = "( %s & %s )" % (e, num(c, t))
    elif form == "plus":
        e = "( %s + %s )" % (e, num(c, t))
    elif form == "minus":
        e = "( %s - %s )" % (e, num(c, t))
    elif form == "mod":
        e = "( %s %% %s )" % (e, num(r.choice([2, 3, 10, 256, 1000]), t))
    elif form == "choose" and vars_:
        v, vt, lo, hi = next(l for l in loops if l[0] in vars_)
        e = "( %s < %s ? %s : %s )" % (v, num(r.randint(lo, hi), "uint32_t"), e, num(c, t))
    return e, t, m.name


def trap_text(loops, tr):
    """`the loops are not at the trap`, as C++."""
    parts = []
    for (v, t, _, _), x in zip(loops, tr):
        if t == "bool":
            parts.append("!%s" % v if x else v)
        else:
            parts.append("%s != %s" % (v, num(x, "uint32_t")))
    return " || ".join(parts)


def label(case, d, cxx, c):
    """Whether g++ says the claim holds over its whole range (None: it does not build, or stops)."""
    text = "#include <cstdint>\n#include <cstdio>\n#include \"%s.hpp\"\n" % case.name + claims_main(case, [c], "check") + \
        "\nint main() {\n  return claim_0();\n}\n"
    rc, _ = build_run(cxx, d, "label", text, timeout=60)
    return {0: True, 4: False}.get(rc)


def make_claims_wide(case, d, cxx):
    """One or two claims of the forms the claims reader reads: loops (one, two nested, all<uint8_t>(),
    all<bool>()), the object made in the loop or before it, calls handed a loop's variable (twice, to a
    method of two), and a HOLDS of comparisons, `&&`, `||`, `!` and `?:`, of numbers made with `+ - % &`.
    Each said where g++'s sweep puts it: true, or false at a trap alone (out of run small's sight)."""
    r = case.rng
    names = {m.name for m in case.methods}
    for i in range(r.randint(1, 2)):
        # what the claim is drawn to test: a mix; or each of the forms a planted bug of the claims
        # needs, which a mix draws in about 2 claims of 100 (the measure of 2026-12-19): `<` false at
        # its trap, a `-` that decides, `!`, an all<bool>() false at true, what put stored
        focus = r.choice(["mix", "mix", "lt", "minus", "not", "bool", "put"])
        if focus == "put" and not {"put", "at", "push"} <= names:
            focus = "mix"
        loops, before, calls, traps = wide_shape(case, case.methods, focus)
        probes = [wide_probe(case, case.methods, loops) for _ in range(2)]
        if focus == "put":
            j = r.choice([c[1][0] for c in calls if c[0] == "put"] + ["v0"])
            probes = [("d.at( %s )" % j, "uint64_t", "at")]
        probes = [p for p in probes if p]
        if not probes:
            return
        bools = [m for m in case.methods if m.const and m.ret == "bool"]
        ask = None          # a const method that gives a bool, as a condition of its own
        if bools and focus == "mix" and r.random() < 0.4:
            m = r.choice(bools)
            vars_ = [v for v, t, _, _ in loops if t != "bool"]
            args = [r.choice(vars_) if vars_ and r.random() < 0.6 else num(r.choice(edges(case, "uint32_t")), "uint32_t") for _ in m.params]
            ask = ("d.%s( %s )" % (m.name, ", ".join(args)), "uint32_t", m.name)
            probes.append(ask)
        uses = [m for m, _ in calls] + [p[2] for p in probes]
        sk = Claim("s", loops, calls, "true", True, uses, before=before, probes=[p[0] for p in probes], traps=traps)
        rc, out = build_run(cxx, d, "sweep", claims_main_program(case, [sk], "sweep"), timeout=60)
        if rc != 0:
            continue
        got = swept(out)
        misread = None      # of put's claims: what at( j ) gives at the trap with put's two arguments swapped
        if focus == "put":
            swapped = [(m, a[::-1] if m == "put" else a) for m, a in calls]
            sk2 = Claim("s", loops, swapped, "true", True, uses, probes=sk.probes, traps=traps)
            rc2, out2 = build_run(cxx, d, "sweep", claims_main_program(case, [sk2], "sweep"), timeout=60)
            if rc2 == 0:
                misread = swept(out2).get((0, 0), (0, 0, {}))[2]
        (e, t, _), (mn, mx, at) = probes[0], got.get((0, 0), (0, 0, {}))
        want = r.random() < 0.4            # true; else false at a trap alone
        k = r.randrange(len(traps))
        tv = at.get(k)
        trap = trap_text(loops, traps[k])
        top = 2 ** WIDTH[t] - 1
        form = r.choice(["eq", "eq", "order", "not", "both", "range", "two"])
        if focus in ("lt", "minus", "not"):
            form = focus
        elif focus == "bool":
            form = r.choice(["eq", "order", "not"])
        elif focus == "put":
            form = "eq"
        if ask:
            form = "bool"
            _, _, at3 = got.get((0, len(probes) - 1), (0, 0, {}))
            tv = at3.get(k)
        if tv is None:
            form = "range"
        if form == "eq" and focus == "put" and not want and misread and misread.get(k) not in (None, tv):
            cond = "%s || %s == %s" % (trap, e, num(misread[k], t))
        elif form == "bool":
            # true at the trap where it says what the method gives there
            cond = "%s || %s%s" % (trap, "" if bool(tv) == want else "!", ask[0])
        elif form == "eq":
            cond = "%s || %s == %s" % (trap, e, num(tv if want else (tv + 1) & top, t))
        elif form == "order":
            op = r.choice(["<", "<=", ">", ">="])
            # true at the trap: < tv+1, <= tv, > tv-1, >= tv; false: < tv, <= tv-1, > tv, >= tv+1
            a = {"<": tv + 1, "<=": tv, ">": tv - 1, ">=": tv}[op] if want else {"<": tv, "<=": tv - 1, ">": tv, ">=": tv + 1}[op]
            # (never one that holds of every value or of none, which the compiler warns of, -Werror)
            if not 0 <= a <= top or (op, a) in (("<=", top), (">=", 0), ("<", 0), (">", top)):
                op, a = "==", tv if want else (tv + 1) & top
            cond = "%s || %s %s %s" % (trap, e, op, num(a, t))
        elif form == "lt" and (tv < top if want else tv > 0):
            cond = "%s || %s < %s" % (trap, e, num(tv + 1 if want else tv, t))
        elif form == "minus":
            c = r.choice([1, 3, 255, 0x10000, 12345])
            v = (tv - c) & top
            # false: what a misreading gives there (`+` for `-`, or the sides swapped), so that a
            # prover reading it so would prove it
            bad = r.choice([(tv + c) & top, (c - tv) & top])
            cond = "%s || ( %s - %s ) == %s" % (trap, e, num(c, t), num(v if want else (bad if bad != v else (v + 1) & top), t))
        elif form == "not" or form == "lt":
            cond = "%s || !( %s != %s )" % (trap, e, num(tv if want else (tv + 1) & top, t))
        elif form == "both":
            # true at the trap: between min(tv, least) and tv; false: from tv + 1 up
            if want or tv < top:
                lo_b, hi_b = (min(tv, mn), tv) if want else (tv + 1, max(tv + 1, mx))
                if lo_b == 0 and hi_b == top:
                    hi_b = tv          # (want, tv the top: the claim is of every value; said so below)
                if lo_b == 0:
                    cond = "%s || ( !( %s > %s ) && %s <= %s )" % (trap, e, num(hi_b, t), e, num(hi_b, t)) if hi_b < top else "%s || %s == %s" % (trap, e, num(tv, t))
                elif hi_b == top:
                    cond = "%s || ( %s >= %s && !( %s < %s ) )" % (trap, e, num(lo_b, t), e, num(lo_b, t))
                else:
                    cond = "%s || ( %s >= %s && %s <= %s )" % (trap, e, num(lo_b, t), e, num(hi_b, t))
            else:
                cond = "%s || %s == %s" % (trap, e, num(0, t))
        elif form == "two" and len(probes) > 1:
            (e2, t2, _), (mn2, mx2, at2) = probes[1], got.get((0, 1), (0, 0, {}))
            tv2 = at2.get(k, mn2)
            cond = "%s || %s == %s || %s == %s" % (trap, e, num((tv + 1) & top, t), e2, num(tv2 if want else (tv2 + 1) & (2 ** WIDTH[t2] - 1), t2))
        else:
            # over the whole range: tight (true) or one past (false where it is reached, often an end)
            if r.random() < 0.5 and mx < top:
                cond = "%s <= %s" % (e, num(mx if want else max(mx - 1, 0), t)) if mx > 0 or want else "%s == 0u" % e
            elif mn > 0:
                cond = "%s >= %s" % (e, num(mn if want else mn + 1, t))
            else:
                continue        # (no bound that is not of every value)
        said = cond + " " + " ".join(a for _, args in calls for a in args)
        if any(not re.search(r"\b%s\b" % v, said) for v, _, _, _ in loops):
            continue        # (a loop's variable named nowhere: the compiler warns of it, -Werror)
        c = Claim("c%d" % i, loops, calls, cond, want, uses, before=before,
                  after="d.invariant()" if before and r.random() < 0.5 else None)
        if before and r.random() < 0.5:
            c.cond = "d.invariant() && ( %s )" % c.cond        # carried: it names no loop's variable
        truth = label(case, d, cxx, c)
        if truth is None:
            continue
        c.true = truth
        c.name = "c%d_%s" % (i, "true" if truth else "false")
        case.claims.append(c)


def claims_main_program(case, claims, mode):
    return "#include <cstdint>\n#include <cstdio>\n#include \"%s.hpp\"\n" % case.name + claims_main(case, claims, mode) + \
        "\nint main() {\n" + "".join("  { int r = claim_%d(); if ( r ) return r; }\n" % i for i in range(len(claims))) + "  return 0;\n}\n"


# ---------------------------------------------------------------- the prover's verdict

def prove(case, d, prover, env, methods=None, claims=None, timeout=900):
    """Write the case into d, run prove.sh, drafting the claims' proof when it asks for one.
    Gives (verdict, the prover's output). Verdicts: refused, left, claims-left, proof-fails, run-small-false,
    claims-fail, compare-differs, compare-stops, model-stops, proved, proved-with-claims, other."""
    ms = case.methods if methods is None else methods
    cs = case.claims if claims is None else claims
    for sub in ("model", "claims", "proofs"):
        shutil.rmtree(os.path.join(d, sub), ignore_errors=True)
        os.makedirs(os.path.join(d, sub))
    shutil.rmtree(os.path.join(d, "gen"), ignore_errors=True)
    shutil.rmtree(os.path.join(d, "build"), ignore_errors=True)
    with open(os.path.join(d, "model", case.name + ".hpp"), "w") as f:
        f.write(case.hpp(ms))
    if cs:
        with open(os.path.join(d, "claims", case.name + ".claims.cpp"), "w") as f:
            f.write(case.claims_cpp(cs))
    e = dict(env, DOMAIN=d)
    log = ""
    for attempt in range(2):
        try:
            p = subprocess.run(["sh", os.path.join(prover, "prove.sh"), case.name], cwd=d, env=e, capture_output=True,
                               text=True, timeout=timeout)
            out = p.stdout + p.stderr
        except subprocess.TimeoutExpired:
            return "timeout", log
        log += out
        if attempt == 0 and cs and "ClaimsProof.lean: No such file" in out:
            de = dict(e, LEAN_PATH="build", PATH=os.path.dirname(env["LEAN"]) + os.pathsep + e.get("PATH", ""))
            dr = subprocess.run([env["PYTHON"], os.path.join(prover, "draft.py"), case.name + "Claims"], cwd=d, env=de,
                                capture_output=True, text=True, timeout=timeout)
            log += dr.stdout + dr.stderr
            continue
        break
    return verdict(case.name, out, bool(cs)), log


def verdict(c, out, claims):
    if "prooc: refused" in out or "FAIL: %s: claims/%s.claims.cpp is not read" % (c, c) in out:
        return "refused"
    if "the model and the C++ differ" in out:
        return "compare-differs"
    if "the C++ stopped on the comparison's script" in out:
        return "compare-stops"
    if "the model stopped, or the invariant did not hold" in out:
        return "model-stops"
    if re.search(r"LEFT by draft.py in proofs/%sProof.lean" % c, out):
        return "left"
    if re.search(r"LEFT by draft.py in proofs/%sClaimsProof.lean" % c, out) or "ClaimsProof.lean: No such file" in out:
        return "claims-left"
    if "it is false, a claim held none" in out:
        # a claim false run small is the prover declining; a memory error or an overflow there, in a
        # class already PROVED, is its proof held of a model that is not the C++
        if re.search(r"^PROVED %s:" % c, out, re.M) and ("runtime error" in out or "AddressSanitizer" in out):
            return "run-small-ub"
        return "run-small-false"
    if re.search(r"PROVED %s, as claims" % c, out):
        return "proved-with-claims"
    if re.search(r"^PROVED %s:" % c, out, re.M) and not claims:
        return "proved"
    if "a proof does not hold" in out:
        return "proof-fails"
    if re.search(r"^PROVED %s:" % c, out, re.M):
        return "claims-fail"
    return "other"


SANE_SEED = 0         # its safe methods: get, shift, below, tick, set, PROVED at ee55bf4 (2026-12-18)

FINDING_VERDICTS = ("compare-differs", "compare-stops", "model-stops", "run-small-ub")


def judge(case, d, prover, env, cxx, methods=None, claims=None):
    """(verdict, finding or None, the prover's output, the witness's output)."""
    ms = case.methods if methods is None else methods
    cs = case.claims if claims is None else claims
    v, log = prove(case, d, prover, env, ms, cs)
    if v in FINDING_VERDICTS:
        return v, v, log, ""
    # the class may be PROVED though its claims are not (false run small, LEFT, failing): what is
    # PROVED, and only that, g++ runs
    if not re.search(r"^PROVED %s:" % case.name, log, re.M):
        return v, None, log, ""
    proved_claims = cs if v == "proved-with-claims" else []
    rc, wout = build_run(cxx, d, "witness", witness_cpp(case, ms, proved_claims))
    if rc is None:
        return v, None, log, "witness did not build: " + wout
    if rc == 0:
        return v, None, log, wout
    if rc == 3:
        return v, "invariant-false", log, wout
    if rc == 4:
        return v, "holds-false", log, wout
    return v, "sanitizer" if "runtime error" in wout or "AddressSanitizer" in wout else "witness-exit-%d" % rc, log, wout


def minimize(case, d, prover, env, cxx, kind):
    """Take away each method, then each claim, keeping it away where the finding is still `kind`."""
    ms, cs = list(case.methods), list(case.claims)
    changed = True
    while changed:
        changed = False
        for i in range(len(cs)):
            trial = cs[:i] + cs[i + 1:]
            if judge(case, d, prover, env, cxx, ms, trial)[1] == kind:
                cs, changed = trial, True
                break
        if changed:
            continue
        for i in range(len(ms)):
            trial = ms[:i] + ms[i + 1:]
            if not trial:
                continue
            tc = [c for c in cs if all(any(m.name == x for m in trial) for x in c.uses)]
            if judge(case, d, prover, env, cxx, trial, tc)[1] == kind:
                ms, cs, changed = trial, tc, True
                break
    return ms, cs


def one(seed, work, prover, env, cxx, do_min, claims_mode=False):
    t0 = time.time()
    case = Case(seed, claims_mode)
    d = os.path.join(work, "cases", str(seed))
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(os.path.join(d, "model"))
    with open(os.path.join(d, "model", case.name + ".hpp"), "w") as f:
        f.write(case.hpp())
    (make_claims_wide if claims_mode else make_claims)(case, d, cxx)
    v, finding, log, wout = judge(case, d, prover, env, cxx)
    why = ""
    if v in ("refused", "left", "claims-left", "proof-fails", "other", "run-small-false"):
        lines = [l for l in log.splitlines() if re.search(r"refused|LEFT|FAIL|  \S+\.(hpp|cpp):", l)]
        why = " | ".join(lines[:3])[:400]
    rec = {"seed": seed, "verdict": v, "finding": finding, "why": why, "wrong": [m.name for m in case.methods if m.wrong],
           "methods": [m.name for m in case.methods], "claims": len(case.claims),
           "false_claims": sum(1 for c in case.claims if not c.true), "tags": sorted({t for m in case.methods for t in m.tags})}
    if finding:
        ms, cs = (minimize(case, d, prover, env, cxx, finding) if do_min else (case.methods, case.claims))
        v2, f2, log2, w2 = judge(case, d, prover, env, cxx, ms, cs)
        fd = os.path.join(work, "findings", str(seed))
        shutil.rmtree(fd, ignore_errors=True)
        os.makedirs(fd)
        for name, text in [(case.name + ".hpp", case.hpp(ms)), (case.name + ".claims.cpp", case.claims_cpp(cs) if cs else ""),
                           ("witness.cpp", witness_cpp(case, ms, cs if v2 == "proved-with-claims" else [])),
                           ("prover.log", log2), ("witness.out", w2)]:
            if text:
                with open(os.path.join(fd, name), "w") as f:
                    f.write(text)
        rec["minimized"] = {"methods": [m.name for m in ms], "claims": [c.name for c in cs], "finding": f2}
        rec["witness"] = w2.strip().splitlines()[:3]
    else:
        shutil.rmtree(d, ignore_errors=True)
    rec["seconds"] = round(time.time() - t0, 1)
    return rec


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--seeds", default="0:32", help="A:B, the seeds A to B-1 (default 0:32)")
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("TEST_JOBS", os.cpu_count() or 1)))
    ap.add_argument("--keep", default=os.path.join(HERE, "..", "build", "difftest"), help="where cases, findings and results.jsonl go")
    ap.add_argument("--prover", default=HERE, help="the prover/ directory to test (default: this one)")
    ap.add_argument("--no-minimize", action="store_true")
    ap.add_argument("--no-start-check", action="store_true", help="run the cases though the start's class is not PROVED (to measure a prover that proves less)")
    ap.add_argument("--first", action="store_true", help="stop at the first finding (a measure: how many cases until one)")
    ap.add_argument("--claims", action="store_true", help="the claims' cases: classes the prover proves, and claims of every form the claims reader reads, false only inside their ranges or true")
    ap.add_argument("--show", type=int, help="print the case of this seed (class, then the claims g++'s sweep gives) and stop")
    a = ap.parse_args()
    cxx = os.environ.get("CXX", "c++")
    if a.show is not None:
        case = Case(a.show, a.claims)
        d = os.path.join(os.path.abspath(a.keep), "show")
        shutil.rmtree(d, ignore_errors=True)
        os.makedirs(os.path.join(d, "model"))
        with open(os.path.join(d, "model", case.name + ".hpp"), "w") as f:
            f.write(case.hpp())
        (make_claims_wide if a.claims else make_claims)(case, d, cxx)
        print(case.hpp())
        print(case.claims_cpp())
        return 0
    lean, python = os.environ.get("LEAN"), os.environ.get("PYTHON")
    if not lean or not os.path.exists(lean) or not python:
        print("difftest: cannot start: set LEAN (Lean 4.36.0's bin/lean) and PYTHON (a Python with libclang)")
        return 2
    a0, a1 = (int(x) for x in a.seeds.split(":"))
    work = os.path.abspath(a.keep)
    os.makedirs(work, exist_ok=True)
    prover = os.path.abspath(a.prover)
    env = dict(os.environ, LEAN=lean, PYTHON=python, CXX=cxx,
               PROVER_CACHE=os.environ.get("PROVER_CACHE", os.path.join(work, "cache")),
               DRAFT_WORKERS=os.environ.get("DRAFT_WORKERS", "1"))    # (one Lean a case: the cases are what runs at once)
    # First, that the prover proves at all here: a lane whose every case is "other" (the prelude not
    # compiling, a missing tool) would pass having tested nothing (SE1/T2)
    sane = Case(SANE_SEED)
    sane.methods = [m for m in sane.methods if not m.wrong]
    sd = os.path.join(work, "cases", "sane")
    shutil.rmtree(sd, ignore_errors=True)
    os.makedirs(sd)
    v, log = prove(sane, sd, prover, env, claims=[])
    sane_finding = v in FINDING_VERDICTS        # its proof held, and the prover's own comparison objected
    if sane_finding:
        print("FINDING the start's class (seed %d, its safe methods): %s; its files in %s" % (SANE_SEED, v, sd), flush=True)
    elif v != "proved" and not a.no_start_check:
        print("\n".join(log.strip().splitlines()[-8:]))
        print("difftest: cannot start: the prover does not prove a class every prover here proves (seed %d, its safe methods): %s" % (SANE_SEED, v))
        return 2
    t0 = time.time()
    counts, findings = {}, []
    shutil.rmtree(os.path.join(work, "findings"), ignore_errors=True)     # (of this run alone)
    with open(os.path.join(work, "results.jsonl"), "w") as res, \
            concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
        futs = {ex.submit(one, s, work, prover, env, cxx, not a.no_minimize, a.claims): s for s in range(a0, a1)}
        for f in concurrent.futures.as_completed(futs):
            if f.cancelled():
                continue
            rec = f.result()
            res.write(json.dumps(rec) + "\n")
            res.flush()
            counts[rec["verdict"]] = counts.get(rec["verdict"], 0) + 1
            if rec["finding"]:
                findings.append(rec)
                print("FINDING seed %d: %s (%s); minimized: %s; %s" % (rec["seed"], rec["finding"], rec["verdict"],
                      rec.get("minimized"), " / ".join(rec.get("witness", []))), flush=True)
                if a.first:
                    for g in futs:
                        g.cancel()
    print("difftest: seeds %d:%d, %d cases in %d s: %s" % (a0, a1, sum(counts.values()), time.time() - t0,
          ", ".join("%s %d" % kv for kv in sorted(counts.items()))))
    if findings or sane_finding:
        print("difftest: FAIL: %d PROVED seen false (cases in %s/findings/)" % (len(findings) + sane_finding, work))
        return 1
    print("difftest: PASS (no PROVED seen false; a test: it shows only the values it ran)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
