#!/bin/sh
# judge.sh: does the prover still write, byte for byte, what it wrote? And do its rules still say
# what they said? It proves every class of the prover's own (model/, sample/), and then nothing
# under gen/ may differ from what is committed. Quick (about two minutes); the full judgment of a
# change is this, then test_prooc.py, then the project's tools/check.sh.
#     LEAN=... PYTHON=... sh prover/judge.sh [--interpreted] [DOMAIN...]
# DOMAIN...: those domains alone (prover/domains.py list names them): their members, and what they use
# before them. With none, every class: said in the last line, which was it.
# --interpreted: the compiled audit is held as well to the audit as Lean interprets its text, on every
# proof audited (a run of Lean each, 99 of them, that no key covers). The whole
# check gives it (tools/check.sh with no word: a pre-release's; the owner, 2026-12-29: "can that be done
# on a pre-release?"); --lite, a merge's gate and a run by hand do not, and the last line says which it was.
set -e
cd "$(dirname "$0")"
: "${LEAN:?set LEAN}" "${PYTHON:?set PYTHON}"
export LEAN PYTHON SUBJECT="$PWD/sample"
mkdir -p build     # (a fresh clone has none: tools/check-at.sh runs here in one)
if [ "$1" = --audit ]; then     # --audit build/C.audit: the interpreted audit of C says what the compiled one said
    c=$(basename "$2" .audit)
    own=$(mktemp -d "$PWD/build/.writes.XXXXXX")     # (sealed: it imports a proof, prove.sh)
    r=0; LEAN_PATH=build sh lean.sh "$own" "$LEAN" --run build/Audit.lean "$c" 2>&1 | cmp -s - "$2" || r=1
    rm -rf "$own"
    [ "$r" = 0 ] || { echo "judge: FAIL: the compiled audit and the interpreted one differ on $c ($2)"; exit 1; }
    exit 0
fi
interp=""; [ "$1" != --interpreted ] || { interp=--interpreted; shift; }
case "$1" in
    -*) echo "judge: cannot start: $1 is not --interpreted, nor a domain (prover/domains.py list)"; exit 2 ;;
esac
# (each class after what it uses, in one run: a class it uses is proved in the run that proves it, prove.sh)
fail() { tail -n 5 build/judge.log; echo "judge: FAIL: a class of the prover's own is no longer proved"; exit 1; }
CLASSES="Gauge Tally Bits Zeros Ration Fuse Frame Stamp Mark Keeper Label Opener Score Board Shelf Percent Dial Histogram Checksum frame_begins bounded_of Tank Latest Inbox Latch fits Jar Water Tray Station Bounds larger Pile Lowest smaller least_or_throw imp_greater greater Holder Gather Clerk Meter Seats Line Digits Envelope Kept Courier Twice Head Fields Sender Receiver Sender_Receiver FramedSender FramedReceiver FramedSender_FramedReceiver Porter Lamp Key append decimal_digits append_number pour Keg holds serves pull pair Source ready Vat Keg_fits_Source Vat_fits_Source prep Piece quick Tags Mix"
# Each class in a process of its own, side by side, after what it imports (prove_many.py: what it
# prints and where it stops are one run's); JUDGE_JOBS=1: one run of prove.sh, one class after another.
of="every class"
if [ $# -gt 0 ]; then     # (the domains named: their members, and what they use, in the order above)
    of="the domains $*"
    CLASSES=$("$PYTHON" domains.py run "$@") || { echo "$CLASSES"; exit 2; }
fi
if [ "${JUDGE_JOBS:-0}" = 1 ]; then
    sh prove.sh $CLASSES > build/judge.log 2>&1 || fail
else
    "$PYTHON" prove_many.py $CLASSES > build/judge.log 2> build/judge-jobs.log || fail
fi
# The audit runs as a program compiled from Audit.lean (prove.sh). With --interpreted it is held here to
# the audit as Lean interprets its text, on every proof audited above: the two say the same, word for word.
# Each proof's at once, as many at a time as the machine has cores (JUDGE_JOBS says otherwise), each
# by this script run again for it alone (--audit, above).
if [ -n "$interp" ]; then
    jobs=${JUDGE_JOBS:-0}; [ "$jobs" != 0 ] || jobs=$(getconf _NPROCESSORS_ONLN)
    n=$(ls build/*.audit | wc -l)
    ls build/*.audit | xargs -P "$jobs" -n 1 sh "$PWD/judge.sh" --audit || { echo "judge: FAIL: the compiled audit and the interpreted one differ (above)"; exit 1; }
    interpreted="interpreted audit: held on $n proofs"
else
    interpreted="interpreted audit: not run here, a pre-release's check"
fi
changed=$(git status --porcelain -- gen)
[ -z "$changed" ] || { echo "$changed" | head -n 10; echo "judge: FAIL: what is generated differs from what is committed (git diff -- prover/gen)"; exit 1; }
onc=$(grep '^PROVED' build/judge.log | grep -c 'for every S that keeps' || true)
echo "judge: ok: $(grep -c '^PROVED' build/judge.log) proved, $onc of them on a condition (for every S that keeps a vocabulary's laws; $(grep -c '^FITS' build/judge.log || true) classes shown to keep one) ($(grep -c '^READING .*: reading checked' build/judge.log) readings checked by the kernel, the rest trusted: prover/build/judge.log, READING), gen/ is as committed; $interpreted; of $of"
