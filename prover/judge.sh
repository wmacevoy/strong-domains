#!/bin/sh
# judge.sh: does the prover still write, byte for byte, what it wrote? And do its rules still say
# what they said? It proves every class of the prover's own (model/, sample/), and then nothing
# under gen/ may differ from what is committed. Quick (about two minutes); the full judgment of a
# change is this, then test_prooc.py, then the project's tools/check.sh.
#     LEAN=... PYTHON=... sh prover/judge.sh
set -e
cd "$(dirname "$0")"
: "${LEAN:?set LEAN}" "${PYTHON:?set PYTHON}"
export LEAN PYTHON SUBJECT="$PWD/sample"
mkdir -p build     # (a fresh clone has none: tools/check-at.sh runs here in one)
# (each class after what it uses, in one run: a class it uses is proved in the run that proves it, prove.sh)
fail() { tail -n 5 build/judge.log; echo "judge: FAIL: a class of the prover's own is no longer proved"; exit 1; }
sh prove.sh Gauge Tally Bits Zeros Ration Fuse Frame Stamp Mark Keeper Label Opener Score Board Shelf Percent Dial Histogram Checksum frame_begins bounded_of Tank Latest Inbox Latch fits Jar Water Tray Station Bounds larger Pile Lowest smaller least_or_throw imp_greater greater Holder Gather Clerk Meter Seats Line Digits Envelope Kept Courier Twice Head Fields Sender Receiver Sender_Receiver FramedSender FramedReceiver FramedSender_FramedReceiver Lamp Key append decimal_digits append_number pour Piece quick Tags Mix > build/judge.log 2>&1 || fail
# The audit runs as a program compiled from Audit.lean (prove.sh). Here it is held to the audit as
# Lean interprets its text, on every proof audited above: the two say the same, word for word.
n=0
for a in build/*.audit; do
    c=$(basename "$a" .audit)
    own=$(mktemp -d "$PWD/build/.writes.XXXXXX")     # (sealed: it imports a proof, prove.sh)
    LEAN_PATH=build sh capped.sh --writes "$own" "$LEAN" --run build/Audit.lean "$c" 2>&1 | cmp -s - "$a" \
        || { echo "judge: FAIL: the compiled audit and the interpreted one differ on $c ($a)"; exit 1; }
    rm -rf "$own"
    n=$((n + 1))
done
changed=$(git status --porcelain -- gen)
[ -z "$changed" ] || { echo "$changed" | head -n 10; echo "judge: FAIL: what is generated differs from what is committed (git diff -- prover/gen)"; exit 1; }
echo "judge: ok: $(grep -c '^PROVED' build/judge.log) proved ($(grep -c '^READING .*: reading checked' build/judge.log) readings checked by the kernel, the rest trusted: prover/build/judge.log, READING), gen/ is as committed, and the compiled audit says what the interpreted one says on $n proofs"
