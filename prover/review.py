#!/usr/bin/env python3
"""review.py C: C's invariant, said beside its PROVED, for the person who audits it.

A proof shows that the invariant holds, not that it is the one the code means: that is what a
review reads. This prints the invariant as the model has it from the C++, or that the class has
none (then each method is proved safe from any state). It judges nothing, fails nothing, and runs
no Lean (2026-12-13: it once also asked the automatic proof, of each method, whether it was safe
without the invariant; that cost up to 5 GB a class and told the reviewer nothing to decide: a
method safe from any state, or an invariant of true, does no harm). Run where prove.sh runs.
"""
import re
import sys


def main():
    c = sys.argv[1]
    model = open("gen/%sModel.lean" % c).read()
    inv = re.search(r"^def Inv .*?: Prop := (.*)$", model, re.M)
    text = inv.group(1).strip() if inv else None
    if len(sys.argv) > 2:       # (what is written over a vocabulary: proved on a condition, which the line says)
        print("REVIEW %s: a condition, not a fact: all that is proved of it is %s" % (c, sys.argv[2]))
    if text is None or "the class says none" in model or text == "True":
        print("REVIEW %s: no invariant: each method is proved safe from any state" % c)
    else:
        print("REVIEW %s: invariant: %s" % (c, text))


if __name__ == "__main__":
    main()
