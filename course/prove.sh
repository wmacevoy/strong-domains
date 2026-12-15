#!/bin/sh
# course/prove.sh NAME: prove the course's class NAME (or the exchange A_B, below), whose files stand together in one folder of
# course/: NAME.hpp (the class, or the function NAME), NAME.proof.lean (the proof of what is owed), and, if there are,
# NAME.claims.cpp (what is claimed, as a test that cannot be run) and NAME.claims-proof.lean.
# It puts them where the prover looks (build/course/NAME) and runs prover/prove.sh. The tools are
# this project's: tools/lean.sh and pixi install make them (or set LEAN and PYTHON).
set -e
cd "$(dirname "$0")/.."
name=${1:?course/prove.sh NAME: which class}
: "${LEAN:=$PWD/.tools/lean-4.36.0-linux/bin/lean}" "${PYTHON:=$PWD/.pixi/envs/default/bin/python}"
export LEAN PYTHON
W=$PWD/build/course/$name
rm -rf "$W/model" "$W/claims" "$W/proofs" "$W/from" && mkdir -p "$W/model" "$W/claims" "$W/proofs"
# NAME A_B, an exchange of the two ends A.hpp and B.hpp beside A_B.claims.cpp (lesson 12): each end
# proved, then what is claimed of every run the network can make of them (prover/README.md, "What is
# claimed of an exchange").
x=$(find course -name "$name.claims.cpp" | head -n 1)
if [ ! -f "$(dirname "$x")/$name.hpp" ] && [ -n "$x" ] && [ "${name#*_}" != "$name" ]; then
    at=$(dirname "$x"); a=${name%%_*}; b=${name#*_}
    [ -f "$at/$a.hpp" ] && [ -f "$at/$b.hpp" ] || { echo "course: no $a.hpp and $b.hpp beside $x"; exit 2; }
    mkdir -p "$W/from"
    for e in "$a" "$b"; do
        echo "$e.hpp" > "$W/from/$e"
        [ ! -f "$at/$e.proof.lean" ] || cp "$at/$e.proof.lean" "$W/proofs/${e}Proof.lean"
    done
    cp "$x" "$W/claims/$name.claims.cpp"
    [ ! -f "$at/$name.claims-proof.lean" ] || cp "$at/$name.claims-proof.lean" "$W/proofs/${name}ClaimsProof.lean"
    SUBJECT=$PWD/$at DOMAIN=$W exec prover/prove.sh "$a" "$b" "$name"
fi
at=$(dirname "$(find course -name "$name.hpp" | head -n 1)")
[ -f "$at/$name.hpp" ] || { echo "course: no $name.hpp under course/"; exit 2; }
if grep -q "^class $name\b" "$at/$name.hpp"; then
    cp "$at"/*.hpp "$W/model/"
else
    # NAME.hpp is a function, not a class (quicksort, lesson 11): read where it stands, as the
    # prover reads a function of another program (prover/README.md, from/)
    mkdir -p "$W/from" && echo "$name.hpp function" > "$W/from/$name"
    SUBJECT=$PWD/$at; export SUBJECT
fi
[ ! -f "$at/$name.proof.lean" ] || cp "$at/$name.proof.lean" "$W/proofs/${name}Proof.lean"
[ ! -f "$at/$name.claims.cpp" ] || cp "$at/$name.claims.cpp" "$W/claims/$name.claims.cpp"
[ ! -f "$at/$name.claims-proof.lean" ] || cp "$at/$name.claims-proof.lean" "$W/proofs/${name}ClaimsProof.lean"
DOMAIN=$W prover/prove.sh "$name"
