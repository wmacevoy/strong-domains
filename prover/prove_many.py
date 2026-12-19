#!/usr/bin/env python3
"""prove_many.py CLASS...: what `sh prove.sh CLASS...` does, each class in a process of its own, as
many at a time as JUDGE_JOBS says (the machine's cores if not set), and each only once every class
whose Lean it imports, or that it uses, has passed. Prints what prove.sh would have printed, class by
class in the order given; exit 1 where prove.sh would have stopped, at the same class. judge.sh runs it.

Why it says the same as one run of prove.sh:
- what each class is proved with is what prove.sh's one run hands it: PROVE_AFTER names the classes
  before it, so its claims are read with each (--with, --file), as in one run;
- what a class reads of another is (a) that class's tree, gen/U.tree, which the claims read of every
  class before (claims.py), and (b) the compiled Lean of the classes it uses or imports. (a) is
  written for every class first, each by a run of prove.sh with READ_ONLY=1 of its own, side by side
  (prooc.py reads a class, and each class it uses, from their sources, not from gen/), before any
  class is proved; written again by the class's own run, byte for byte the same (gen/ is held to what
  is committed), by a rename (prooc.py), so it is never read half written. (b) is a dependency: a
  class starts only when each class whose module its own Lean files import (followed by
  replay.imports, never listed by hand), or that its from/ file names (uses, codec, an exchange's two
  ends), has passed; an import that is not of a class named, nor of the prover's library or Lean's
  own, makes it wait for every class before it. Once a class has passed, its Lean files are read
  again: an import of a class it did not wait for (a file its own run wrote anew) makes it run again,
  after every class before it.
- where the one run stops at the first class that fails, this stops starting classes after the
  first that fails, finishes those before it, and prints up to the first that failed, in order.
JUDGE_JOBS=1: the one run of prove.sh itself, as before (judge.sh).
"""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import replay   # noqa: E402  (its reading of a Lean file's imports: the same the keys are made by)

LIB = {"ProocCore", "Prooc", "Network", "NetworkFacts", "Frames", "Cxx", "Audit"}
SUFFIXES = ("Model", "Owed", "Proof", "Diff", "ClaimsOwed", "ClaimsProof", "Laws", "Instance",
            "LawsOwed", "LawsProof", "Exchange")


def own_files(c):
    """The Lean files of C's own modules, as prove.sh writes and reads them."""
    fs = [os.path.join("gen", c + s + ".lean") for s in SUFFIXES if s not in ("Proof", "ClaimsProof")]
    fs += [os.path.join("proofs", c + s + ".lean") for s in ("Proof", "ClaimsProof")]
    fs += [os.path.join("gen", "Reading", c + s + ".lean") for s in ("Owed", "Proof")]
    return [f for f in fs if os.path.isfile(f)]


def owner_of(module, classes):
    """The class of `module` (`XModel`, `Reading.XProof`, ...), or None if it is of none of them."""
    name = module[len("Reading."):] if module.startswith("Reading.") else module
    for c in classes:
        if name.startswith(c) and name[len(c):] in SUFFIXES:
            return c
    return None


def deps(c, classes):
    """The classes before C that C waits for (a set of names); all before it where that cannot be said."""
    before = classes[:classes.index(c)]
    every = set(before)
    exchange = os.path.isfile(os.path.join("claims", c + ".claims.cpp")) and not os.path.isfile(os.path.join("model", c + ".hpp")) \
        and (not os.path.isfile(os.path.join("from", c)) or open(os.path.join("from", c)).read().startswith(("codec ", "frames")))
    if not os.path.isfile(os.path.join("proofs", c + ("ClaimsProof" if exchange else "Proof") + ".lean")):
        return every      # (draft.py writes one: what it imports is not known before)
    out = set()
    if exchange:          # its two ends, as prove.sh finds them among the classes before it
        out |= {p for p in before for q in before if p + "_" + q == c} | {q for p in before for q in before if p + "_" + q == c}
    fr = os.path.join("from", c)
    if os.path.isfile(fr):
        for line in open(fr).read().splitlines():
            w = line.split()
            if len(w) == 2 and w[0] in ("uses", "codec"):
                out.add(w[1])
    for f in own_files(c):
        try:
            mods = replay.imports(open(f, "rb").read(), f)
        except replay.NoKey:
            return every
        for m in mods:
            if m.split(".")[0] in replay.TOOLCHAIN or m in LIB:
                continue
            o = owner_of(m, classes)
            if o == c:
                continue
            if o is None or o not in every:
                return every
            out.add(o)
    if not out <= every:
        return every
    return out


def read_all(classes, jobs):
    """READ_ONLY=1 prove.sh C, for each class C, at most jobs at once: whether every one passed."""
    waiting, running, ok = list(classes), {}, True
    while waiting or running:
        while waiting and len(running) < jobs:
            c = waiting.pop(0)
            env = dict(os.environ, READ_ONLY="1", PROVE_AFTER=" ".join(classes[:classes.index(c)]))
            p = subprocess.Popen(["sh", os.path.join(HERE, "prove.sh"), c], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env)
            running[p.pid] = p
        pid, status = os.wait()
        if running.pop(pid, None) is not None and os.waitstatus_to_exitcode(status) != 0:
            ok, waiting = False, []
    return ok


def main(classes):
    jobs = int(os.environ.get("JUDGE_JOBS", "0")) or os.cpu_count()
    os.makedirs("build/judge", exist_ok=True)
    say = lambda s: print("prove_many: " + s, file=sys.stderr, flush=True)
    # every class's tree first (claims.py reads the tree of each class before its own): each class read
    # in a run of its own (READ_ONLY=1: prooc.py reads a class and those it uses from their sources,
    # never another's gen/), side by side
    t = time.monotonic()
    if not read_all(classes, jobs):
        say("a class is not read: proved in one run, as before")
        return subprocess.run(["sh", os.path.join(HERE, "prove.sh")] + classes).returncode
    say("read every class first: %.1f s" % (time.monotonic() - t))
    waits = {c: deps(c, classes) for c in classes}
    passed, failed, running, rerun = set(), set(), {}, set()
    waiting = list(classes)
    took = {}
    while waiting or running:
        stop = min((classes.index(c) for c in failed), default=len(classes))
        waiting = [c for c in waiting if classes.index(c) < stop]
        for c in list(waiting):
            if len(running) >= jobs:
                break
            if waits[c] <= passed:
                waiting.remove(c)
                log = open(os.path.join("build", "judge", c + ".log"), "w")
                env = dict(os.environ, PROVE_AFTER=" ".join(classes[:classes.index(c)]))
                p = subprocess.Popen(["sh", os.path.join(HERE, "prove.sh"), c], stdout=log, stderr=subprocess.STDOUT, env=env)
                running[p.pid] = (c, p, log, time.monotonic())
        if not running:
            break
        pid, status = os.wait()
        if pid not in running:
            continue
        c, p, log, start = running.pop(pid)
        p.returncode = os.waitstatus_to_exitcode(status)
        log.close()
        took[c] = time.monotonic() - start
        if p.returncode != 0:
            failed.add(c)
            continue
        now = deps(c, classes)
        if not now <= waits[c] and c not in rerun:
            # its own run wrote Lean that imports a class it did not wait for: again, after all before it
            say("%s imports %s, which it did not wait for: proved again after every class before it" % (c, " ".join(sorted(now - waits[c]))))
            rerun.add(c)
            waits[c] = set(classes[:classes.index(c)])
            waiting.insert(0, c)
            continue
        passed.add(c)
    stop = min((classes.index(c) for c in failed), default=len(classes))
    for c in classes[:stop + 1]:
        path = os.path.join("build", "judge", c + ".log")
        if c in passed or c in failed:
            sys.stdout.write(open(path).read())
    sys.stdout.flush()
    for c in sorted(took, key=took.get, reverse=True)[:5]:
        say("%s: %.1f s" % (c, took[c]))
    return 1 if failed or len(passed) < len(classes) else 0


if __name__ == "__main__":
    os.chdir(os.environ.get("DOMAIN", HERE))
    sys.exit(main(sys.argv[1:]))
