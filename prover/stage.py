#!/usr/bin/env python3
"""stage.py -- each stage after the reader, run alone from a saved tree (docs/QUEUE.md item 62): what
prooc.py writes of a class after it has read it, written from gen/C.tree and nothing else.

    python3 stage.py model|owed|laws|compare gen/C.tree... [-o OUT] [--steps N]

  model     CModel.lean
  owed      COwed.lean
  laws      of a class with laws: C.abi, CInstance.lean (laws.py --domain then writes
            CLaws.lean and the rest, from the tree and the claims part)
  compare   CDiff.lean, C_diff.cpp, C.script
  facts     said, not written: `owed N`, the statements owed; `invariant said|none` (prove.sh's report)

prooc.py writes each of these by the same functions (written), so a stage run alone writes what
prooc.py wrote, byte for byte (test_prooc.py, stages_alone). The claims (claims.py) and an exchange
(exchange.py, exchange_claims.py) are stages of their own already, reading the trees.
"""
import argparse
import os
import sys

from cxxtypes import naming, tree_naming
from compare import emit_diff_cpp, emit_diff_cpp_generic, emit_diff_lean, emit_diff_lean_generic, emit_script
import laws
from model import emit_model
from owed import emit_owed, owed_fields
import treefile

STAGES = ("model", "owed", "laws", "compare")


def written(k, stage, steps=2000):
    """What the stage writes of the tree k: [(file name, text)]. `said`, what the model says it was read
    from, and `header`, what the comparison's C++ includes, are the tree's (prooc.py puts them there)."""
    if getattr(k, "vocabulary", False):
        return []       # (REQ19/DOM-5, point 5) a vocabulary has no code: no model, nothing owed of one, nothing to compare (its laws: laws.py --domain)
    if stage in ("model", "owed"):
        with naming(**tree_naming(k, by_laws=True)):       # the model and what is owed: each such domain by its laws
            return [(k.name + "Model.lean", emit_model(k, k.said))] if stage == "model" else \
                   [(k.name + "Owed.lean", emit_owed(k, k.said))]
    # (REQ19/DOM-5, point 5) what is written over a vocabulary, which has no code and no model: there is no real
    # thing to plug in or to run, so no CInstance and no comparison is written of it (prove.sh says NOT COMPARED)
    # (and what uses, at a class by its fit, what is written over one: that one has no model to plug in)
    no_model = any(getattr(u, "vocabulary", False) for u in k.uses.values()) or bool(getattr(k, "fits", ()))
    with naming(**tree_naming(k, by_laws=False)):      # the comparison runs the real thing: each such domain's model, as its ABI
        if stage == "laws":
            return [f for f in laws.emit(k, owed_fields)[0] if not (no_model and f[0].endswith("Instance.lean"))] if k.laws_self else []
        if stage == "compare" and no_model:
            return []
        if stage == "compare":
            return [(k.name + "Diff.lean", "".join("import %sInstance\n" % u for u in k.seen_by_laws) +
                     (emit_diff_lean_generic(k) if k.generic else emit_diff_lean(k))),
                    (k.name + "_diff.cpp", emit_diff_cpp_generic(k, k.header) if k.generic else emit_diff_cpp(k, k.header)),
                    (k.name + ".script", emit_script(k, steps))]
    raise ValueError("stage: no stage %r (%s)" % (stage, ", ".join(STAGES)))


def facts(k):
    """What prove.sh says of a class it has proved, from its tree, not from the Lean written of it:
    how many statements are owed, and whether the class says an invariant."""
    with naming(**tree_naming(k, by_laws=True)):
        owed = len(owed_fields(k).said)
    return ["owed %d" % owed, "invariant %s" % ("none" if k.inv is None and not k.is_function else "said")]


def main():
    ap = argparse.ArgumentParser(description="a stage after the reader, from a saved tree")
    ap.add_argument("stage", choices=STAGES + ("facts",))
    ap.add_argument("trees", nargs="+", metavar="tree")
    ap.add_argument("-o", "--out", default="gen")
    ap.add_argument("--steps", type=int, default=2000)
    args = ap.parse_args()
    if args.stage == "facts":       # (said, not written: prove.sh reads them)
        for path in args.trees:
            print("\n".join(facts(treefile.read(open(path, encoding="utf-8").read()))))
        return 0
    out = []
    for path in args.trees:
        out += written(treefile.read(open(path, encoding="utf-8").read()), args.stage, args.steps)
    os.makedirs(args.out, exist_ok=True)
    for name, text in out:
        open(os.path.join(args.out, name), "w").write(text)
        print("stage: %s/%s" % (args.out, name))
    return 0


if __name__ == "__main__":
    sys.exit(main())
