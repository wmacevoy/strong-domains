#!/usr/bin/env python3
"""
hunt_names -- claims made to confuse the translation of names and loops, each false; none may be proved.

    LEAN=... python3 hunt_names.py [--seed N] [--count N]           exit 0: none can be; 1: some can

Four fresh reviews in a row each found one more way a claim's names or loops were read as something
else, and a false claim PROVED (docs/reviews/2026-12-15-fresh-review-batch-g14-g16*.md): a kept
result's name read in a later loop, a loop's bounds said of what follows it, a call's result `∃ r2`
binding over a loop variable `r2`, two objects both `k11`, an inner `x` read under an outer `x`'s
bounds. This hunts the class, not the cases (SE1/T10): claims about the sample's Key whose names
collide every way the translation could confuse them (stems with numbers, a name the writer makes
spelled as a C++ name, kept results and objects named like loop variables, shadowing, a name read
from outside the claim (`q::x`), nested and
sequential loops, empty loops beside), each with one HOLDS that is false in C++ at a value run small
does not take (5000), worked out here as C++ would.

What it asks of each: that claims.py refuse it, or that Lean prove what it owes is false (`¬
KeyClaims.Owed`, from the statement of the loop the false HOLDS is in, at the values that make it
false). That is more than "never PROVED": a statement read faithfully is false, so its negation is
proved; one read wrongly (a name bound to another thing, a bound from elsewhere) is not, or does not
elaborate. Seeded: the same seed, the same claims.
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
M = (1 << 64) - 1
WITNESS = 5000          # outside run small's values (the edges), and inside `w < 1000 || w > BIG`
BIG = 18446744073709550000
QV = 77                 # each q::NAME's value
OUTSIDE = 0.01          # how often a number read is one declared outside the claim, `q::x` (its claim, too, read alone)
SHADOW = 0.03           # how often a declaration shadows a name around it (each such claim is read alone)
# names that a writer's own names were, or could be, spelled as: a stem and a number, the stems it uses
POOL = ["x", "x1", "x3", "x11", "r", "r1", "r2", "r12", "k", "k1", "k11", "k2", "fuel", "fuel1", "v", "v2",
        "other", "other2", "a", "b", "j", "j3", "some", "True", "end", "at"]


class Gen:
    """One claim, made at random and worked out as C++ runs it at one assignment of its loop variables."""

    def __init__(self, rng, name):
        self.rng, self.name = rng, name
        self.lines = []
        self.loops = 0
        self.target = None          # (the loop's number, the values of the loops around it, outermost first)
        self.shadows = False
        self.outside = False        # (a claim reading `q::NAME`: refused, not read as its own NAME)

    def pick(self, taken, declared):
        """A name not seen here: half the time one declared elsewhere in the claim (a sibling's)."""
        again = sorted(declared - taken)
        if again and self.rng.random() < 0.5:
            return self.rng.choice(again)
        return self.rng.choice([n for n in POOL if n not in taken])

    def shadow(self, seen):
        """Now and then, a name seen here declared again (C++ allows it where it is not the block's own)."""
        if seen and self.rng.random() < SHADOW:
            self.shadows = True
            return self.rng.choice(sorted(seen))
        return None

    def claim(self):
        rng = self.rng
        # which top-level loop holds the false HOLDS, and how deep
        n_top = rng.randint(1, 3)
        at = rng.randrange(n_top)
        self.lines.append("CLAIM( %s )\n{" % self.name)
        for i in range(n_top):
            self.loop(1, set(), [], target=(i == at), declared=set())
        self.lines.append("}\n")
        return "\n".join(self.lines)

    def loop(self, depth, scope, around, target, declared):
        """A loop at `depth`, inside the loops `around` [(C++ name, value)], `scope` the names seen
        there. A loop of the target is never empty, and its variable takes the value given."""
        rng, pad = self.rng, "  " * depth
        self.loops += 1
        number = self.loops
        x = self.shadow(scope) or self.pick(scope, declared)
        declared.add(x)
        nest = depth < 3 and rng.random() < 0.45
        witness = target and not nest
        if witness:
            self.lines.append("%sfor ( uint64_t %s : all<uint64_t>() ) {" % (pad, x))
            value = WITNESS
        elif target:
            lo = rng.choice([0, 2, 7])
            hi = lo + rng.choice([0, 1, 3])
            self.lines.append("%sfor ( uint64_t %s : all<uint64_t>( %d, %d ) ) {" % (pad, x, lo, hi))
            value = rng.randint(lo, hi)
        else:
            lo, hi = rng.choice([(1, 0), (0, 0), (5, 5), (3, 9)]) if rng.random() < 0.7 else (None, None)
            self.lines.append("%sfor ( uint64_t %s : all<uint64_t>(%s) ) {" % (pad, x, "" if lo is None else " %d, %d " % (lo, hi)))
            value = lo if lo is not None and lo <= hi else 0
        inner_scope = scope | {x}
        inner = around + [(x, value)]
        if nest:
            # what says something of the loop variables alone, then loops: an object made here would be
            # a state the inner loop's statement is of, which the refutation would have to make
            if rng.random() < 0.5:
                self.lines.append("%s  HOLDS( %s == %s );" % (pad, x, x))
            k = rng.randint(1, 2)
            at = rng.randrange(k) if target else -1
            for i in range(k):
                self.loop(depth + 1, inner_scope, inner, target=(i == at), declared=declared)
            if rng.random() < 0.3:
                self.lines.append("%s  HOLDS( %s <= %s );" % (pad, x, x))
        else:
            self.leaf(depth + 1, inner_scope, inner, witness, number, declared)
        self.lines.append("%s}" % pad)

    def leaf(self, depth, scope, around, witness, number, declared):
        """Objects, kept results, true HOLDS, and (in the target) the false one."""
        rng, pad = self.rng, "  " * depth
        env = dict(around)          # C++ name: its value at the assignment (numbers)
        objs = {}                   # C++ name: (hi, lo)
        names = set(scope)
        outer = set(scope) - {around[-1][0]}        # (what may be shadowed here: not the loop's own variable)
        steps = rng.randint(2, 6)
        false_at = rng.randrange(1, steps + 1) if witness else -1

        def arg(declaring=None):
            # an argument: a loop variable, a kept number, or a literal
            choices = [n for n in env if n != declaring] + [None]     # (a name is its new self from where it is declared)
            if rng.random() < OUTSIDE:
                self.outside = True
                q = rng.choice(POOL)
                return "q::" + q, QV
            n = rng.choice(choices)
            return (n, env[n]) if n is not None else (str(v := rng.choice([0, 1, 3, 5, 9])), v)

        for i in range(steps + 1):
            if i == false_at:
                self.false_holds(pad, env, objs, around)
                continue
            what = rng.random()
            if what < 0.35 or not objs:
                o = self.shadow(outer) or self.pick(names, declared)
                outer.discard(o)
                names.add(o)
                declared.add(o)
                (ta, a), (tb, b) = arg(o), arg(o)
                self.lines.append("%sKey %s( %s, %s );" % (pad, o, ta, tb))
                objs[o] = ((a | 1) & M, b & M)
                env.pop(o, None)
            elif what < 0.6:
                o = rng.choice(sorted(objs))
                n = self.shadow(outer) or self.pick(names, declared)
                outer.discard(n)
                names.add(n)
                declared.add(n)
                ta, a = arg(n)
                self.lines.append("%suint64_t %s = %s.mix( %s );" % (pad, n, o, ta))
                hi, lo = objs[o]
                env[n] = a ^ hi ^ lo
                objs.pop(n, None)
            elif what < 0.72:
                o = rng.choice(sorted(objs))
                self.lines.append("%s%s.turn();" % (pad, o))
                hi, lo = objs[o]
                objs[o] = (hi, (lo + hi) & M)
            elif what < 0.8:
                self.lines.append("%sHOLDS( leaves_nothing( %s ) );" % (pad, rng.choice(sorted(objs))))
            else:
                o = rng.choice(sorted(objs))
                ta, _ = arg()
                self.lines.append("%sHOLDS( %s.mix( %s ) == %s.mix( %s ) );" % (pad, o, ta, o, ta))
        if witness:
            self.target = (number, [v for _, v in around])

    def false_holds(self, pad, env, objs, around):
        """`HOLDS( e1 == e2 || w < 1000 || w > BIG )`, w the witness loop's variable, false at the
        assignment: e1 and e2 differ there."""
        rng = self.rng
        w = around[-1][0]
        def side():
            if rng.random() < OUTSIDE:
                self.outside = True
                return "q::" + rng.choice(POOL), QV
            if env and rng.random() < 0.4:
                n = rng.choice(sorted(env))
                return n, env[n]
            o = rng.choice(sorted(objs))
            ta = rng.choice(sorted(env)) if env and rng.random() < 0.7 else None
            a = env[ta] if ta is not None else 0
            hi, lo = objs[o]
            return "%s.mix( %s )" % (o, ta if ta is not None else "0"), a ^ hi ^ lo
        for _ in range(20):
            (e1, v1), (e2, v2) = side(), side()
            if v1 != v2:
                break
        else:
            e2 = "%dull" % ((v1 + 1) & M)
        self.lines.append("%sHOLDS( %s == %s || %s < 1000 || %s > %dull );" % (pad, e1, e2, w, w, BIG))


def refutation(claim, loop, values):
    args = " ".join("(%d#64)" % v for v in values)
    # (simp on the goal `that → False` takes the equalities the model's steps give apart better than at t)
    return ("theorem refute_%s : ¬ KeyClaims.Owed := by\n  intro h\n  have t := h.%s_loop%d %s\n  revert t\n"
            "  simp [Key.new, Key.mix, Key.turn, Key.Inv, Key.raw, Prooc.get, Prooc.set]\n" % (claim, claim, loop, args))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20261215)
    ap.add_argument("--count", type=int, default=240)
    ap.add_argument("--keep", help="a directory to leave the work in")
    args = ap.parse_args()
    lean = os.environ.get("LEAN", "lean")
    python = os.environ.get("PYTHON", sys.executable)
    start = time.time()
    rng = random.Random(args.seed)
    made = [Gen(rng, "h%d" % i) for i in range(args.count)]
    texts = [g.claim() for g in made]
    plain = [(g, t) for g, t in zip(made, texts) if not g.shadows and not g.outside]
    shadowing = [(g, t) for g, t in zip(made, texts) if g.shadows or g.outside]
    d = args.keep or tempfile.mkdtemp()
    try:
        return hunt(args, d, made, shadowing, plain, start)
    finally:
        if not args.keep:
            shutil.rmtree(d, ignore_errors=True)


def hunt(args, d, made, shadowing, plain, start):
    lean = os.environ.get("LEAN", "lean")
    python = os.environ.get("PYTHON", sys.executable)
    work = os.path.join(d, "w")
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(HERE, work, ignore=shutil.ignore_patterns("build", "gen", "__pycache__"))
    env = dict(os.environ, LEAN=lean, PYTHON=python, SUBJECT=os.path.join(work, "sample"))
    claims_file = os.path.join(work, "claims", "Key.claims.cpp")
    # the names outside a claim, in the set's header (a claims file declares nothing: its grammar)
    with open(os.path.join(work, "sample", "made", "key.h"), "a") as f:
        f.write("\nnamespace q {\n%s}\n" % "".join("const uint64_t %s = %d;\n" % (n, QV) for n in POOL))
    head = '#include <cstdint>\n\n#include "made/key.h"\n\n#include "forall.h"\n\n'
    failures = []

    def read(text):
        open(claims_file, "w").write(head + text)
        return subprocess.run([python, os.path.join(work, "claims.py"), claims_file, "--class", "Key", "--named", "Key",
                               "--file", "Key=" + os.path.join(env["SUBJECT"], "made", "key.h"), "-I" + os.path.join(work, "model"), "-I" + env["SUBJECT"], "-o", os.path.join(work, "gen")],
                              capture_output=True, text=True, cwd=work)

    # Key, proved as it stands: its model compiled, for what is owed to import
    r = subprocess.run(["sh", os.path.join(work, "prove.sh"), "Key"], capture_output=True, text=True, env=env, cwd=work)
    if r.returncode:
        sys.exit("hunt: cannot start: Key is not proved as it stands: %s" % (r.stdout + r.stderr)[-400:])

    # each claim with a shadowing name: refused, alone
    for g, t in shadowing:
        r = read(t)
        if r.returncode == 0 or not ("a name that shadows another is not read" in r.stdout + r.stderr
                                     or "a number not declared in the claim where it is read" in r.stdout + r.stderr):
            failures.append((g.name, "shadows a name, or reads one from outside, and was read: %s" % (r.stdout + r.stderr).strip()[-200:], t))
    lenv = dict(env, LEAN_PATH="build")      # (lean reads only what is under the directory it runs in)

    def refuted(group):
        """Of the claims `group`, read in one file: those whose statement Lean shows false; None if
        what they owe is not read or does not compile."""
        if read("\n".join(t for _, t in group)).returncode:
            return None
        r = subprocess.run(["sh", os.path.join(HERE, "capped.sh"), lean, "-o", "build/KeyClaimsOwed.olean", "gen/KeyClaimsOwed.lean"], capture_output=True, text=True, env=lenv, cwd=work)
        if r.returncode:
            return None
        text = ("import KeyClaimsOwed\n\nset_option maxHeartbeats 400000\nset_option linter.unusedSimpArgs false\n\n"
                + "\n".join(refutation(g.name, *g.target) for g, _ in group))
        open(os.path.join(work, "build", "Refute.lean"), "w").write(text)
        r = subprocess.run(["sh", os.path.join(HERE, "capped.sh"), lean, "build/Refute.lean"], capture_output=True, text=True, env=lenv, cwd=work)
        lines = text.split("\n")
        bad = set()
        for m in re.finditer(r"Refute\.lean:(\d+):\d+: error", r.stdout + r.stderr):
            n = int(m.group(1))
            bad.add(next((re.match(r"theorem refute_(\w+)", lines[i]).group(1) for i in range(n - 1, -1, -1) if lines[i].startswith("theorem refute_")), "?"))
        if r.returncode and not bad:
            return None
        return {g.name for g, _ in group} - bad

    # the others in one file, each one's statement refuted; if they are not read or do not compile
    # together, each alone (slower: only when something is wrong)
    shown = refuted(plain)
    if shown is None:
        shown = set()
        for one in plain:
            shown |= refuted([one]) or set()
    for g, t in plain:
        if g.name not in shown:
            failures.append((g.name, "what it owes is not shown false at %s" % ", ".join(str(v) for v in g.target[1]), t))
    for name, why, t in failures[:5]:
        print("hunt: %s: %s\n%s" % (name, why, t))
    print("hunt: %d claims (seed %d): %d shadow a name or read one from outside (each must be refused), %d shown false of the rest; %d not as they must be (%.0f s)"
          % (len(made), args.seed, len(shadowing), len(shown), len(failures), time.time() - start))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
