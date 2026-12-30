#!/usr/bin/env python3
"""
hunt_code -- C++ written to confuse the reader's binding of names; each must be read as C++ binds it.

    PYTHON=... python3 hunt_code.py [--seed N] [--count N] [--keep DIR]     exit 0: each as it must be; 1: not

hunt_names.py varies claims, never the code they are about, and found none of the review findings
that followed it (`q::bounds` read as the local `bounds`, `q::take_in` given `take_in`'s contract):
each was in the code. This varies the code (SE1/T10): a function, or a class's method, over a local
object of a class it uses and local numbers, beside declarations of the same spellings in every
other place C++ has: a namespace's object, variable and constant, a class's static member, a
using-declaration at file scope, a class of the used class's spelling in another namespace (with an
overload of its method), a field, a parameter of a field's spelling, a nested scope's local of an
outer one's spelling. Names come from one small pool, so they collide.

The oracle is not the reader. The generator knows what each use names, as it writes it (it writes
`q::x` or `S::x`, a bare name only where it knows C++'s lookup), and from that alone what must
happen (the rule of reader.py's docstring and docs/PROPOSAL_names-by-declaration.md):
  - refused (prooc exits 2), if a use names state outside the function (a namespace's or a class's
    variable or object), a local is of the other class of the used class's spelling, or a
    declaration's name is one already in scope;
  - read (exit 0) otherwise, and then the model is unchanged, but for the renaming, when every
    declaration is renamed consistently (every local, parameter and field to NAME_l, every
    declaration outside to NAME_o): a use bound to another declaration than C++'s comes out as
    another name, or the renamed copy is refused.
No Lean: each program is read (READ_ONLY=1 prove.sh), twice. Seeded: the same seed, the same code.
"""
import argparse
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
POOL = ["x", "y", "u", "n", "bounds", "k"]
U_H = """#pragma once
#include <cstdint>
class U
{
public:
  U() noexcept : n( 0 ) {}
  void put( uint32_t x ) noexcept { n = x; }
  uint32_t get() const noexcept { return n; }
  bool invariant() const { return true; }
private:
  uint32_t n;
};
"""


class Prog:
    """One program, made at random: its text at a renaming, and what must become of it."""

    def __init__(self, rng, shape):
        self.rng, self.shape = rng, shape
        r = rng
        # what is declared outside the function, by name: "obj" (q::NAME, a q::B), "var" (q::NAME, a
        # number), "const" (q::NAME, a constant), "static" (S::NAME, a static member), "sconst" (S::NAME, a
        # static constant); and which of them a using-declaration at file scope names
        self.outside = {n: r.choice(["obj", "var", "const", "static", "sconst"]) for n in r.sample(POOL, r.randint(1, 4))}
        self.using = [n for n, k in self.outside.items() if k in ("obj", "var", "const") and r.random() < 0.4]
        self.fields = r.sample(POOL, 2) if shape == "class" else []
        self.decoy = r.random() < 0.15          # a local of q::U, the other class of the used class's spelling
        self.refused = False
        self.why = []

    # --- writing, at a renaming: `l` the suffix of the program's own names, `o` of the outside's
    def text(self, l, o):
        self.l, self.o = l, o
        r = random.Random(self.seed)
        self.refused, self.why, self.avoid = False, [], None
        ns = ["#pragma once", "#include <cstdint>", "namespace q {",
              "struct B { uint32_t c = 3; uint32_t get() noexcept { return c++; } uint32_t get( uint32_t k ) noexcept { return c + k; }"
              " void put( uint32_t x ) noexcept { c = x; } };",
              "class U { public: uint32_t get() const noexcept { return 9; } uint32_t get( uint32_t k ) const noexcept { return k; }"
              " void put( uint32_t ) noexcept {} };"]
        st = ["struct S {"]
        for n, k in self.outside.items():
            if k == "obj":
                ns.append("inline B %s%s;" % (n, o))
            elif k == "var":
                ns.append("inline uint32_t %s%s = 5;" % (n, o))
            elif k == "const":
                ns.append("const uint32_t %s%s = 7;" % (n, o))
            elif k == "static":
                st.append("  static inline uint32_t %s%s = 11;" % (n, o))
            else:
                st.append("  static constexpr uint32_t %s%s = 13;" % (n, o))
        ns.append("}")
        ns += st + ["};"] + ["using q::%s%s;" % (n, o) for n in self.using]
        self.scopes = [[]]          # the names in scope, innermost last: (name, what) what "param", "num", "obj", "field"
        params = r.sample(POOL, 2)
        for p in params:
            self.declare(p, "param", r)
        body = self.body(r)
        sig = "uint32_t %%s( uint32_t %s%s, uint32_t %s%s ) noexcept" % (params[0], l, params[1], l)
        if self.shape == "function":
            f = ["#pragma once", "#include <cstdint>", '#include "u.h"', '#include "ns.h"', "",
                 "inline " + sig % "hunted", "{"] + body + ["}"]
        else:
            f = ["#pragma once", "#include <cstdint>", '#include "u.h"', '#include "ns.h"', "",
                 "class Hunted", "{", "public:",
                 "  Hunted() noexcept : %s ) {}" % " ), ".join("%s%s( %d" % (x, l, i) for i, x in enumerate(self.fields)),
                 "  " + sig % "go", "  {"] + ["  " + x for x in body] + ["  }", "  bool invariant() const { return true; }", "private:"] + \
                ["  uint32_t %s%s;" % (x, l) for x in self.fields] + ["};"]
        return "\n".join(ns) + "\n", "\n".join(f) + "\n"

    def visible(self):
        return {n: w for s in self.scopes for n, w in s}

    def declare(self, n, what, r):
        if n in self.visible() and self.visible()[n] != "field":
            self.refused = True
            self.why.append("%s declared where one is in scope" % n)
        self.scopes[-1].append((n, what))

    def use(self, r, want):
        """A use of a number (want "num") or of an object (want "obj"), as text; what it names is known."""
        l, o = self.l, self.o
        # (not the name being declared: in its own first value C++ binds it to itself)
        mine = [(n, w) for n, w in self.visible().items() if (w == "obj") == (want == "obj") and w != "decoy" and n != self.avoid]
        if self.shape == "class" and want == "num":
            mine += [(n, "field") for n in self.fields if n != self.avoid]
        if mine and r.random() < 0.85:
            n, w = r.choice(mine)
            if w == "field" and (n in self.visible() or r.random() < 0.5):
                return "this->%s%s" % (n, l)        # (bare, it would be the parameter or local of its spelling)
            return "%s%s" % (n, l)
        kinds = ("obj",) if want == "obj" else ("var", "const", "static", "sconst")
        if self.refused:        # (one reason to refuse a program at most: a second would hide a first read wrongly)
            kinds = tuple(k for k in kinds if k == "const")
        theirs = [(n, k) for n, k in self.outside.items() if k in kinds]
        if not theirs:
            return "%s%s" % (mine[0][0], l) if mine and mine[0][1] != "field" else ("7" if want == "num" else None)
        clash = [(n, k) for n, k in theirs if n in self.visible() or n in self.fields]
        n, k = r.choice(clash if clash and r.random() < 0.7 else theirs)     # (most often of a spelling the program's own has)
        if k not in ("const",):
            self.refused = True
            self.why.append("%s names %s outside" % (n, k))
        if n in self.using and n not in self.visible() and n != self.avoid and (self.shape != "class" or n not in self.fields) and r.random() < 0.5:
            return "%s%s" % (n, o)          # bare: the using-declaration's, as nothing nearer has the name
        return "%s::%s%s" % ("S" if k in ("static", "sconst") else "q", n, o)

    def expr(self, r):
        terms = []
        for _ in range(r.randint(1, 3)):
            if r.random() < 0.3:
                obj = self.use(r, "obj")
                if obj is not None:
                    terms.append("%s.get()" % obj)
                    continue
            terms.append(self.use(r, "num"))
        return " + ".join(terms)

    def body(self, r):
        l = self.l
        out = []
        nums = []
        for _ in range(r.randint(1, 3)):
            free = [x for x in POOL if x not in self.visible() or self.visible()[x] == "field"]
            if not free:
                break
            n = r.choice(free)          # (one of the function's own scope again would not compile)
            if self.decoy and not self.refused and not any(w == "decoy" for s in self.scopes for _, w in s):
                self.declare(n, "decoy", r)
                self.refused = True
                self.why.append("%s is of q::U" % n)
                out.append("  q::U %s%s;" % (n, l))
                continue
            if r.random() < 0.5:
                self.declare(n, "obj", r)
                out.append("  U %s%s;" % (n, l))
            else:
                self.avoid = n
                e = self.expr(r)
                self.avoid = None
                self.declare(n, "num", r)
                nums.append(n)
                out.append("  uint32_t %s%s = %s;" % (n, l, e))
        for _ in range(r.randint(1, 3)):
            c = r.random()
            if c < 0.35:
                obj = self.use(r, "obj")
                if obj is not None:
                    out.append("  %s.put( %s );" % (obj, self.expr(r)))
            elif c < 0.6 and nums:
                out.append("  %s%s = %s;" % (r.choice(nums), l, self.expr(r)))
            else:
                test = "%s < %s" % (self.expr(r), self.expr(r))
                self.scopes.append([])
                quiet = [x for x in POOL if x not in self.visible() or self.visible()[x] == "field"]
                n = r.choice(quiet if self.refused and quiet else POOL)
                self.avoid = n
                e = self.expr(r)
                self.avoid = None
                self.declare(n, "num", r)
                inner = ["    uint32_t %s%s = %s;" % (n, l, e)]
                if nums:
                    inner.append("    %s%s = %s%s + %s;" % (r.choice(nums), l, n, l, self.expr(r)))
                self.scopes.pop()
                out += ["  if ( %s ) {" % test] + inner + ["  }"]
        out.append("  return %s;" % self.expr(r))
        return out


def normal(model, prog):
    """The model's text with the renaming taken out: NAME_l and NAME_o back to NAME."""
    model = re.sub(r"\.hpp:\d+:\d+", ".hpp", model)       # (where, which the renaming moves)
    return re.sub(r"\b(%s)(_l|_o)\b" % "|".join(POOL), r"\1", model)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--keep", help="a directory to work in, kept")
    args = ap.parse_args()
    start = time.time()
    python = os.environ.get("PYTHON", sys.executable)
    d = args.keep or tempfile.mkdtemp()
    work = os.path.join(d, "w")
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
    os.makedirs(os.path.join(work, "sample", "hunt"), exist_ok=True)
    open(os.path.join(work, "sample", "hunt", "u.h"), "w").write(U_H)
    # (U states its laws: the hunted name is at file scope, a domain of its own, and sees U through them alone;
    # since 2026-12-30, the unit is the domain. What is hunted is how the hunted name's own text is read.)
    open(os.path.join(work, "from", "U"), "w").write("hunt/u.h\nlaws\n")
    env = dict(os.environ, PYTHON=python, SUBJECT=os.path.join(work, "sample"), READ_ONLY="1")
    rng = random.Random(args.seed)
    counts = {"refused": 0, "read": 0}
    failures = []

    def run(prog, l, o):
        ns, f = prog.text(l, o)
        open(os.path.join(work, "sample", "hunt", "ns.h"), "w").write(ns)
        open(os.path.join(work, "sample", "hunt", "f.h"), "w").write(f)
        name = "hunted" if prog.shape == "function" else "Hunted"
        open(os.path.join(work, "from", name), "w").write("hunt/f.h%s\nuses U\nincludes hunt/ns.h\n" % (" function" if name == "hunted" else ""))
        shutil.rmtree(os.path.join(work, "gen"), ignore_errors=True)
        r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "U", name], capture_output=True, text=True, env=env, cwd=work)
        model = os.path.join(work, "gen", name + "Model.lean")
        return r.returncode, (r.stdout + r.stderr).strip(), open(model).read() if r.returncode == 0 and os.path.exists(model) else "", ns + f

    try:
        for i in range(args.count):
            prog = Prog(rng, rng.choice(["function", "class"]))
            prog.seed = rng.random()
            got, out, model, text = run(prog, "", "")
            want = 2 if prog.refused else 0
            if got != want:
                failures.append((i, "%s, and it must be %s (%s): %s" % ("refused" if got == 2 else "read" if got == 0 else "exit %d" % got,
                                                                      "refused" if want == 2 else "read", "; ".join(prog.why) or "every use its own",
                                                                      out.splitlines()[-1] if out else ""), text))
                continue
            counts["refused" if got else "read"] += 1
            if got == 0:
                got2, out2, model2, text2 = run(prog, "_l", "_o")
                if got2 != 0 or normal(model2, prog) != normal(model, prog):
                    failures.append((i, "read, and renamed is %s" % ("refused: " + out2.splitlines()[-1] if got2 else "another model"), text2))
    finally:
        if not args.keep:
            shutil.rmtree(d, ignore_errors=True)
    for i, why, text in failures[:3]:
        print("hunt_code: program %d: %s\n%s" % (i, why, text))
    print("hunt_code: %d programs (seed %d): %d refused as they must be, %d read and the same renamed; %d not as they must be (%.0f s)"
          % (args.count, args.seed, counts["refused"], counts["read"], len(failures), time.time() - start))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
