#!/bin/sh
# run_row.sh ROW: in this copy of the project (a copy of its own: it is changed), mutate ROW,
# regenerate every class of the prover's own (READ_ONLY), and for each class whose generated Lean
# changed (and each that imports one that did): compile its model, check its proofs (the class's,
# its claims', its laws'), and run the comparison against the baseline's C++ output. Then the row's
# meaning reds, if it has any (test_prooc.py "meaning red ROW (true)"): with the row mutated, each
# must now fail. Needs a baseline build/ from judge.sh in this copy. Prints one line per class:
#     ROW CLASS changed=.. model=.. proof=.. claims=.. laws=.. compare=..
# and, for a row with meaning reds, `ROW meaning-red=CAUGHT` (a red case failed) or `=missed`.
ROW=$1
cd "$(dirname "$0")/.." || exit 2
T=$(mktemp -d "$PWD/../mtmp.XXXXXX")
: "${LEAN:=$PWD/../.tools/lean-4.36.0-linux/bin/lean}" "${PYTHON:=$PWD/../.pixi/envs/default/bin/python}"
export LEAN PYTHON
export PATH="$(dirname "$LEAN"):$PATH" SUBJECT=$PWD/sample LEAN_PATH=build
L1="Gauge Tally Bits Zeros Ration Fuse Frame Stamp Mark Keeper Label Opener Score Board Shelf Percent Dial Histogram Checksum frame_begins bounded_of Tank Latest"
L2="Inbox Latch fits Jar Water Tray Station Bounds larger Pile Lowest smaller least_or_throw imp_greater greater Holder Gather Clerk Meter Seats Line Digits Envelope Kept Courier Twice Head Fields Sender Receiver Lamp Key append decimal_digits append_number pour Piece quick Tags Mix"
cp -r gen $T/gen.base
for x in $SKIP; do L1=$(echo " $L1 " | sed "s/ $x / /"); L2=$(echo " $L2 " | sed "s/ $x / /"); done
"$PYTHON" measure/mutate.py "$ROW" >/dev/null || { echo "$ROW - mutate=FAIL"; exit 3; }
READ_ONLY=1 sh prove.sh $L1 > $T/ro 2>&1 && READ_ONLY=1 sh prove.sh $L2 >> $T/ro 2>&1 \
    || { echo "$ROW - read=FAIL $(tail -n 2 $T/ro | tr '\n' ' ')"; exit 4; }
redo=" "
for c in $L1 $L2; do
    changed=no
    for f in "${c}Model.lean" "${c}Owed.lean" "${c}Diff.lean" "${c}_diff.cpp" "$c.script" "${c}ClaimsOwed.lean"; do
        [ -f "gen/$f" ] || continue
        cmp -s "gen/$f" "$T/gen.base/$f" || changed=yes
    done
    if [ $changed = no ]; then      # or it imports a module of a class redone
        for f in "gen/${c}Model.lean" "gen/${c}Owed.lean" "proofs/${c}Proof.lean" "gen/${c}ClaimsOwed.lean" "proofs/${c}ClaimsProof.lean"; do
            [ -f "$f" ] || continue
            for m in $(sed -n 's/^import \([A-Za-z_0-9]*\)$/\1/p' "$f"); do
                u=$(echo "$m" | sed 's/\(Model\|Owed\|Proof\|ClaimsOwed\|ClaimsProof\|Laws\|LawsOwed\|LawsProof\|Instance\)$//')
                case "$redo" in *" $u "*) changed=dep ;; esac
            done
        done
    fi
    [ $changed = no ] && continue
    redo="$redo$c "
    st_model=ok; st_proof=ok; st_claims=-; st_laws=-; st_cmp=-
    if ! "$LEAN" -o "build/${c}Model.olean" "gen/${c}Model.lean" > "$T/m" 2>&1; then
        st_model="FAIL($(grep -m1 error "$T/m" | cut -c1-160 | tr ' ' '_'))"; st_proof=-
        rm -f "build/${c}Model.olean" "build/${c}Proof.olean" "build/${c}ClaimsProof.olean"
    else
        "$LEAN" -o "build/${c}Owed.olean" "gen/${c}Owed.lean" >/dev/null 2>&1; timeout 900 "$LEAN" -o "build/${c}Proof.olean" "proofs/${c}Proof.lean" > "$T/p" 2>&1; rc=$?
        [ $rc = 0 ] || { st_proof="fail(rc$rc:$(grep -m1 -o 'error.*' "$T/p" | cut -c1-80 | tr ' ' '_'))"; rm -f "build/${c}Proof.olean"; }
        if [ -f "proofs/${c}ClaimsProof.lean" ]; then
            st_claims=ok
            "$LEAN" -o "build/${c}ClaimsOwed.olean" "gen/${c}ClaimsOwed.lean" >/dev/null 2>&1 && timeout 900 "$LEAN" -o "build/${c}ClaimsProof.olean" "proofs/${c}ClaimsProof.lean" >/dev/null 2>&1 \
                || { st_claims=fail; rm -f "build/${c}ClaimsProof.olean"; }
        fi
        if [ -f "from/$c" ] && grep -q '^laws$' "from/$c"; then
            st_laws=ok
            ( "$PYTHON" laws.py --domain "$c" -o gen && for f in Laws Instance LawsOwed LawsProof; do timeout 900 "$LEAN" -o "build/${c}$f.olean" "gen/${c}$f.lean" || exit 1; done ) >/dev/null 2>&1 \
                || { st_laws=fail; rm -f "build/${c}LawsProof.olean"; }
        fi
        if [ -f "from/$c" ] && grep -q '^compared no' "from/$c"; then st_cmp=not-compared
        else
            timeout 900 "$LEAN" --run "gen/${c}Diff.lean" < "build/$c.script" > "$T/mo" 2>&1
            if ! cmp -s "gen/${c}_diff.cpp" "$T/gen.base/${c}_diff.cpp"; then
                c++ -std=c++20 -DPROOC_CHECKED -Imodel -Igen -Imodel -o "$T/cd" "gen/${c}_diff.cpp" 2>/dev/null && "$T/cd" < "build/$c.script" > "$T/co"
            else cp "build/$c.cpp.out" "$T/co"; fi
            if ! cmp -s "$T/mo" "$T/co"; then st_cmp="CAUGHT($(cmp "$T/mo" "$T/co" 2>&1 | head -1 | sed 's/.*line //'))"
            elif grep -q "MEMORY ERROR\|should not have\|inv=0" "$T/mo"; then st_cmp="CAUGHT(stopped)"
            else st_cmp=missed; fi
        fi
    fi
    echo "$ROW $c changed=$changed model=$st_model proof=$st_proof claims=$st_claims laws=$st_laws compare=$st_cmp"
done
[ "$redo" = " " ] && echo "$ROW - no-class-changed"
if grep -q "(\"$ROW\", " test_prooc.py; then      # a row of MEANING (test_prooc.py)
    "$PYTHON" test_prooc.py "meaning red $ROW (true)" > "$T/meaning" 2>&1
    if grep -q "^FAIL: [1-9]" "$T/meaning"; then echo "$ROW meaning-red=CAUGHT"; else echo "$ROW meaning-red=missed"; fi
fi
rm -rf "$T"
exit 0
