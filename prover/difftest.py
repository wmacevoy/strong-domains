#!/usr/bin/env python3
"""
difftest -- the prover against g++: small classes and claims made at random (seeded), each proved by
the prover as it stands; where it says PROVED, the class is built by g++ under the sanitizers and run.

    PYTHON=... LEAN=... python3 difftest.py [--seeds A:B] [--jobs N] [--keep DIR] [--prover DIR] [--no-minimize]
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
    """A claim: loops over small ranges, calls on a new object, one HOLDS of a const method's result.
    loops: [(var, lo, hi)] (uint32_t); calls: [(method, [arg text])]; look: (method, [arg text]);
    op and bound: the HOLDS is `look OP bound`; true: whether g++'s sweep says it holds."""

    def __init__(self, name, loops, calls, look, op, bound, true):
        self.name, self.loops, self.calls, self.look = name, loops, calls, look
        self.op, self.bound, self.true = op, bound, true

    def holds(self, obj):
        m, args = self.look
        return "%s.%s(%s) %s %s" % (obj, m, ", ".join(args), self.op, lit(self.bound, "uint64_t"))


def lit(v, t):
    if t == "uint64_t" and v > U32:
        return "%dull" % v
    return "%du" % v


class Case:
    """One class and its claims, made from a seed. Everything about it follows from the seed."""

    def __init__(self, seed):
        self.seed = seed
        self.name = "D%d" % seed
        r = self.rng = random.Random(seed)
        self.arr = (r.choice(["uint8_t", "uint32_t", "uint64_t"]), r.choice([1, 2, 3, 4, 5, 7, 8, 16])) if r.random() < 0.8 else None
        self.k = r.choice([0, 1, 7, 100, 255, 256, 1000, 65535, 2 ** 31 - 1, 2 ** 31, U32 - 1]) if r.random() < 0.8 else None
        self.y = r.random() < 0.5
        if not self.arr and self.k is None:
            self.k = 100
        self.methods = []
        kinds = [k for k in KINDS if k[1](self)]
        count = r.randint(2, 4)
        # At most one method wrong: two would hide each other, a case being PROVED only when every
        # statement is, so a prover wrong of one would still be refused for the other (seen 2026-12-19:
        # a planted bug made `sat` provable in a case whose `set` was wrong too)
        wrong_at = r.randrange(count) if r.random() < 0.5 else None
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
            for v, lo, hi in c.loops:
                lines.append("%sfor ( uint32_t %s : all<uint32_t>( %s, %s ) ) {" % (ind, v, lit(lo, "uint32_t"), lit(hi, "uint32_t")))
                ind += "  "
            lines.append("%s%s d;" % (ind, self.name))
            for m, args in c.calls:
                lines.append(("%sd.%s( %s );" if args else "%sd.%s(%s);") % (ind, m, ", ".join(args)))
            lines.append("%sHOLDS( %s );" % (ind, c.holds("d")))
            for _ in c.loops:
                ind = ind[:-2]
                lines.append("%s}" % ind)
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
    saying which and where; mode "sweep": prints each claim's least and greatest looked-at value."""
    out = []
    for i, c in enumerate(claims):
        out.append("static int claim_%d() {" % i)
        if mode == "sweep":
            out.append("  unsigned long long lo = ~0ull, hi = 0;")
        ind = "  "
        for v, lo, hi in c.loops:
            out.append("%sfor ( unsigned long long %s_ = %dull; %s_ <= %dull; %s_++ ) { uint32_t %s = (uint32_t)%s_;" % (ind, v, lo, v, hi, v, v, v))
            ind += "  "
        out.append("%s%s d;" % (ind, case.name))
        for m, args in c.calls:
            out.append("%sd.%s( %s );" % (ind, m, ", ".join(args)))
        m, args = c.look
        out.append("%sunsigned long long got = (unsigned long long)d.%s( %s );" % (ind, m, ", ".join(args)))
        if mode == "sweep":
            out.append("%sif ( got < lo ) lo = got; if ( got > hi ) hi = got;" % ind)
        else:
            vals = " ".join('std::printf( " %s=%%u", %s );' % (v, v) for v, _, _ in c.loops)
            out.append("%s(void)got; if ( !( %s ) ) { std::printf( \"HOLDS false: %s at\" ); %s std::printf( \"\\n\" ); return 4; }"
                       % (ind, c.holds("d"), c.name, vals))
        for _ in c.loops:
            ind = ind[:-2]
            out.append("%s}" % ind)
        if mode == "sweep":
            out.append('  std::printf( "%d %%llu %%llu\\n", lo, hi );' % i)
        out.append("  return 0;")
        out.append("}")
    return "\n".join(out)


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
    sk = [Claim("s%d" % i, l, c, lk, "<=", 0, True) for i, (l, c, lk) in enumerate(shapes)]
    rc, out = build_run(cxx, d, "sweep", witness_cpp(case, case.methods, sk, mode="sweep"), timeout=60)
    if rc != 0:
        return      # the class is not safe on the claims' calls: no claim (the prover will not prove the class)
    got = {}
    for line in out.splitlines():
        p = line.split()
        if len(p) == 3 and p[0].isdigit():
            got[int(p[0])] = (int(p[1]), int(p[2]))
    for i, s in enumerate(sk):
        if i not in got:
            continue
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
        case.claims.append(Claim("c%d_%s" % (i, "true" if true else "one_off"), s.loops, s.calls, s.look, choice, bound, true))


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
            tc = [c for c in cs if all(any(m.name == x for m in trial) for x in [c.look[0]] + [k for k, _ in c.calls])]
            if judge(case, d, prover, env, cxx, trial, tc)[1] == kind:
                ms, cs, changed = trial, tc, True
                break
    return ms, cs


def one(seed, work, prover, env, cxx, do_min):
    t0 = time.time()
    case = Case(seed)
    d = os.path.join(work, "cases", str(seed))
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(os.path.join(d, "model"))
    with open(os.path.join(d, "model", case.name + ".hpp"), "w") as f:
        f.write(case.hpp())
    make_claims(case, d, cxx)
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
    ap.add_argument("--show", type=int, help="print the case of this seed (class, then the claims g++'s sweep gives) and stop")
    a = ap.parse_args()
    cxx = os.environ.get("CXX", "c++")
    if a.show is not None:
        case = Case(a.show)
        d = os.path.join(os.path.abspath(a.keep), "show")
        shutil.rmtree(d, ignore_errors=True)
        os.makedirs(os.path.join(d, "model"))
        with open(os.path.join(d, "model", case.name + ".hpp"), "w") as f:
            f.write(case.hpp())
        make_claims(case, d, cxx)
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
        futs = {ex.submit(one, s, work, prover, env, cxx, not a.no_minimize): s for s in range(a0, a1)}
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
