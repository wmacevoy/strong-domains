#!/bin/sh
# tools/proofs.sh [DOMAIN...]: prove this project's domains with strong-domains' prover, in three
# steps, each refusing the program:
#   1. compile: each header under src/strong compiles alone, every warning an error;
#   2. lint: the prover reads each domain and refuses what has no exact meaning; each entry of a
#      domain's ABI says what it may throw (noexcept, or THROWS); and code that is not proved
#      reaches nothing that expects (a pre);
#   3. prove: for each domain, what it owes (no memory error, every loop ends, the invariant kept)
#      is generated from the C++, and its proof is checked by Lean and audited.
# Success prints "proofs: PASS".
#
# What the proofs rest on and this project does not own is an exact copy of the prover's
# prover/trusted/ file: src/strong/throws.h, checked byte for byte below.
#
# The domain is the namespace Strong; each class or function D of it has its files beside its code in
# src/strong: D.from (which file, and `class Strong::D` or `function Strong::D`: its name with its namespace,
# which says the domain it is of), D.proof.lean (the proof of what D owes), and, if D claims anything, D.claims.cpp
# (the claims) and D.claims-proof.lean (their proof).
#
# The prover is the prover/ directory of a checkout of strong-domains, named by STRONG_DOMAINS
# (here, the repository this tutorial stands in), or PROVER, a prover taken from a pinned commit
# (course/00-hello.md, section 0). The checkout's tools/lean.sh and `pixi install` make Lean and a
# Python with libclang there; or set LEAN and PYTHON.
set -e
cd "$(dirname "$0")/.."
: "${STRONG_DOMAINS:=$PWD/../..}"
: "${LEAN:=$STRONG_DOMAINS/.tools/lean-4.36.0-linux/bin/lean}"
: "${PYTHON:=$STRONG_DOMAINS/.pixi/envs/default/bin/python}"
CC=${CC:-cc}; CXX=${CXX:-c++}
export LEAN PYTHON CC CXX
PROVER=${PROVER:-$STRONG_DOMAINS/prover}

# Each domain, in the order it is proved.
ALL="max MinMax spread"
DOMAINS=${*:-$ALL}

# The trusted copy is the prover's own.
cmp -s src/strong/throws.h "$PROVER/trusted/throws.h" \
    || { echo "proofs: FAIL: src/strong/throws.h is not the prover's trusted/throws.h: keep an exact copy"; exit 1; }

# The prover reads a domain as a directory: from/, proofs/, claims/, and the program as subject/.
W=$PWD/build/proofs
rm -rf "$W" && mkdir -p "$W/from" "$W/proofs" "$W/claims" "$W/subject"
for d in $ALL; do
    cp "src/strong/$d.from" "$W/from/$d"
    [ ! -f "src/strong/$d.proof.lean" ] || cp "src/strong/$d.proof.lean" "$W/proofs/${d}Proof.lean"
    [ ! -f "src/strong/$d.claims.cpp" ] || cp "src/strong/$d.claims.cpp" "$W/claims/$d.claims.cpp"
    [ ! -f "src/strong/$d.claims-proof.lean" ] || cp "src/strong/$d.claims-proof.lean" "$W/proofs/${d}ClaimsProof.lean"
done
tar -c --exclude='*.from' --exclude='*.lean' --exclude='*.claims.cpp' src | tar -x -C "$W/subject"
SUBJECT=$W/subject; SUBJECT_COMMIT=$(git rev-parse HEAD 2>/dev/null || echo none)
export SUBJECT SUBJECT_COMMIT

# 1. compile
for f in src/strong/*.h; do
    echo "#include \"${f#src/}\"" | "$CXX" -std=c++17 -fsyntax-only -Wall -Wextra -Werror -Isrc -x c++ - \
        || { echo "proofs: FAIL: compile: $f"; exit 1; }
done
echo "compile: ok"

# 2. lint
READ_ONLY=1 DOMAIN="$W" "$PROVER/prove.sh" $ALL
STRONG=src/strong DOMAIN="$W" "$PYTHON" "$PROVER/ingress.py" $ALL
STRONG=src/strong INCLUDE="$W/subject" "$PYTHON" "$PROVER/lint.py"

# 3. prove: each after what it uses, in one run. A proof sees all of its own domain (the names of its
# namespace proved before it), and of another domain the laws alone.
ok=""
for d in $DOMAINS; do
    DOMAIN="$W" "$PROVER/prove.sh" $ok "$d" || { echo "proofs: FAIL: $d"; exit 1; }
    ok="$ok $d"
done
echo "proofs: PASS"
