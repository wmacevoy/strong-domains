#!/usr/bin/env python3
"""
measure -- how many of the planted meaning bugs (planted.py) prover/difftest.py finds, and how soon.

    PYTHON=... LEAN=... python3 prover/difftest/measure.py OUT [--ids M1,C2,...] [--seeds A:B] [--jobs N]
                                                           [--witness-alone] [--all-seeds]
    python3 prover/difftest/measure.py --check            each bug's text is in its file once
    python3 prover/difftest/measure.py --summary OUT      what was found, in how many cases and seconds

For each bug: a copy of prover/ in OUT/<id>/prover with the bug planted (never prover/ itself), then
difftest.py over the seeds with --prover that copy, stopping at the first finding (--first; with
--all-seeds, over every seed) and with no start check (a bug that makes the prover prove less is
measured, not refused). A bug of the claims runs the claims' cases (--claims). --witness-alone turns
prove.sh's comparison off in the copy, as it is for a class marked `compared no`: what is found then
is found by the g++ witness alone. Each run's cases and results.jsonl are in OUT/<id>/.
docs/MEASURE_difftest.md has the numbers of 2026-12-19, and how they read.
"""
import argparse
import collections
import glob
import json
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROVER = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import planted   # noqa: E402

# prove.sh's line that reads `compared no` from a class's from/ file (the witness alone replaces it)
UNCOMPARED = """    uncompared=$( [ -f "from/$c" ] && sed -n 's/^compared no //p' "from/$c" || true)"""


def plant(bug, into):
    """A copy of prover/ in `into` with the bug planted; None, saying why, where a text is not there once."""
    mid, row, f, *pairs = bug
    shutil.rmtree(into, ignore_errors=True)
    shutil.copytree(PROVER, into, ignore=shutil.ignore_patterns("build", "__pycache__", "difftest"))
    path = os.path.join(into, f)
    text = open(path).read()
    for old in pairs[0::2]:
        if text.count(old) != 1:
            return "its text is in %s %d times, not once: the prover moved; write the bug again" % (f, text.count(old))
    for old, new in zip(pairs[0::2], pairs[1::2]):
        text = text.replace(old, new)
    with open(path, "w") as out:
        out.write(text)
    return None


def witness_alone(into):
    ps = os.path.join(into, "prove.sh")
    t = open(ps).read()
    if t.count(UNCOMPARED) != 1:
        return "prove.sh's `compared no` line moved"
    with open(ps, "w") as out:
        out.write(t.replace(UNCOMPARED, '    uncompared="the measure: the witness alone"'))
    return None


def order(mid):
    return (mid[0], int(mid[1:]))


def summary(out):
    for d in sorted(glob.glob(os.path.join(out, "*", "results.jsonl")), key=lambda p: order(os.path.basename(os.path.dirname(p)))):
        mid = os.path.basename(os.path.dirname(d))
        rs = sorted((json.loads(line) for line in open(d)), key=lambda r: r["seed"])
        found = [r for r in rs if r["finding"]]
        if found:
            r = found[0]
            upto = [x for x in rs if x["seed"] <= r["seed"]]
            print("%s found: seed %d (%d cases, %d s to it), %s/%s; minimized %s; %s" % (
                mid, r["seed"], len(upto), sum(x["seconds"] for x in upto), r["finding"], r["verdict"],
                r.get("minimized", {}).get("methods"), " / ".join(r.get("witness", []))[:160]))
        else:
            print("%s not found: %d cases, %d s; %s" % (mid, len(rs), sum(r["seconds"] for r in rs),
                                                         dict(collections.Counter(r["verdict"] for r in rs))))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", nargs="?")
    ap.add_argument("--ids", help="comma list (default: every bug)")
    ap.add_argument("--seeds", default="0:30")
    ap.add_argument("--jobs", default="1")
    ap.add_argument("--witness-alone", action="store_true")
    ap.add_argument("--all-seeds", action="store_true", help="run every seed, not stop at the first finding")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--summary", action="store_true")
    a = ap.parse_args()
    want = set(a.ids.split(",")) if a.ids else None
    bugs = [b for b in planted.ALL if want is None or b[0] in want]
    if a.check:
        bad = 0
        for b in bugs:
            mid, row, f, *pairs = b
            text = open(os.path.join(PROVER, f)).read()
            n = [text.count(old) for old in pairs[0::2]]
            if n != [1] * len(n):
                print("%s (%s, %s): its text is there %s times, not once" % (mid, row, f, n))
                bad += 1
        print("measure: %d of %d planted bugs can be planted" % (len(bugs) - bad, len(bugs)))
        return 1 if bad else 0
    if not a.out:
        ap.error("OUT is needed")
    out = os.path.abspath(a.out)
    if a.summary:
        summary(out)
        return 0
    for b in bugs:
        mid, row, f = b[:3]
        d = os.path.join(out, mid)
        why = plant(b, os.path.join(d, "prover")) or (witness_alone(os.path.join(d, "prover")) if a.witness_alone else None)
        if why:
            print("%s (%s, %s): not planted: %s" % (mid, row, f, why), flush=True)
            continue
        flags = ["--no-start-check"] + ([] if a.all_seeds else ["--first"]) + (["--claims"] if planted.lane(b) == "claims" else [])
        t0 = time.time()
        with open(os.path.join(d, "run.log"), "w") as log:
            rc = subprocess.run([sys.executable, os.path.join(PROVER, "difftest.py"), "--seeds", a.seeds, "--jobs", a.jobs,
                                 "--keep", d, "--prover", os.path.join(d, "prover")] + flags, stdout=log, stderr=subprocess.STDOUT,
                                env=dict(os.environ, PROVER_CACHE=os.path.join(d, "cache"))).returncode
        last = open(os.path.join(d, "run.log")).read().strip().splitlines()[-2:]
        print("%s (%s, %s): difftest exit %d in %d s; %s" % (mid, row, f, rc, time.time() - t0, " / ".join(last)), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
