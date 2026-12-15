#!/bin/sh
# Strong::Frames (trusted/frames.h) and its meaning (Frames.lean; docs/QUEUE.md item 56, G4 as
# superseded 2026-12-15), seen green and red: Frames.lean whole, and its theorems (`reach`, `is`,
# `framed_reach`) on Lean's three axioms only; the laws met by a stand-in (Instance.lean), so they are
# no contradiction, and by a codec of a protocol's own layout (Fields.lean: two numbers, then a
# fragment; sample/frames/fields.h); a hand-written byte end that misframes is not its end of terms (Red.lean); Frames.lean
# with its `frames` sealing under the next nonce, refused (its theorem `is` does not go through); and the
# C++ run through `take` and `act` over a stand-in cipher (run.cpp); and Sound.lean, the operation list proved
# sound (its red cases in Renamed.lean; listed.py: the list proved is the generator's). The sample exchange over it is
# proved by prove.sh (claims/FramedSender_FramedReceiver.claims.cpp), and its red cases are here too.
#     LEAN=/path/to/lean PYTHON=python-with-libclang sh prover/frames/check.sh        (under a minute)
set -e
here=$(cd "$(dirname "$0")" && pwd); home=$(dirname "$here")
: "${LEAN:=lean}" "${CXX:=c++}" "${PYTHON:=python3}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
cp "$home/ProocCore.lean" "$home/Prooc.lean" "$home/Network.lean" "$home/Frames.lean" "$home/Sound.lean" "$home/network-spike/Toy.lean" "$here"/*.lean "$home/proofs/FieldsPayloadProof.lean" "$D/"
cd "$D"
# The sample codec's C++ (sample/frames/fields.h) as the generator reads it, and what is owed of it, as
# prove.sh owes it of the sample pair (exchange.py --frames Fields; the fresh review, 2): that it is some
# lawful pe and pd (`Frames.Codes`), proved by proofs/FieldsPayloadProof.lean.
(cd "$home" && for c in Fields:frames/fields.h FramedSender:frames/sender.h FramedReceiver:frames/receiver.h FramedLeak:frames/red/leak.h; do
    "$PYTHON" prooc.py "sample/${c#*:}" --class "${c%%:*}" --as "${c%%:*}" --invariant-may-be-absent -o "$D/fgen" || exit 1; done \
    && "$PYTHON" exchange.py FramedSender FramedReceiver --frames Fields -o "$D/fgen") > "$D/fgen.out" 2>&1 \
    || { cat "$D/fgen.out"; echo "frames: FAIL: fields.h is not read as a domain, or what is owed of it not written"; exit 1; }
cp "$D/fgen/FieldsModel.lean" "$D/fgen/FieldsPayloadOwed.lean" "$D/fgen/FramedSenderModel.lean" "$D/fgen/FramedReceiverModel.lean" "$D/fgen/FramedLeakModel.lean" "$D/fgen/FramedSender_FramedReceiverExchange.lean" .
for m in ProocCore Prooc Network Frames Sound Toy Instance FieldsModel FieldsPayloadOwed FieldsPayloadProof Fields Red FramedSenderModel FramedReceiverModel FramedLeakModel FramedSender_FramedReceiverExchange Renamed; do
    LEAN_PATH=. "$LEAN" -M 2048 -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "frames: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry" "$m.out" || { cat "$m.out"; echo "frames: FAIL: $m.lean is not whole"; exit 1; }
    # (the prelude, the generated models and the agents' proofs, FieldsPayloadProof, Sound and Renamed, may carry linter warnings; sorry none)
    case $m in ProocCore|Prooc|FieldsModel|FieldsPayloadProof|Framed*|Sound|Renamed) ;; *) ! grep -q "warning" "$m.out" || { cat "$m.out"; echo "frames: FAIL: $m.lean has a warning"; exit 1; } ;; esac
done
LEAN_PATH=. "$LEAN" Axioms.lean > axioms.out 2>&1 || { cat axioms.out; echo "frames: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq "$(grep -c "^#print axioms" Axioms.lean)" ] || { cat axioms.out; echo "frames: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "frames: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
# Red (second review, 4): the sample codec with its two numbers swapped, in write and in read alike.
# It keeps the codec's laws (run: what it writes it reads back), so lawful is not enough; it is not
# Fields.pe and Fields.pd, so the proof that its C++ is them must not go through.
mkdir swap && sed 's/put( out, 0, /put( out, @, /; s/put( out, 8, /put( out, 0, /; s/put( out, @, /put( out, 8, /; s/Strong::pub( word( in, 0 ) ), Strong::pair( Strong::pub( word( in, 8 ) )/Strong::pub( word( in, 8 ) ), Strong::pair( Strong::pub( word( in, 0 ) )/' "$home/sample/frames/fields.h" > "$home/sample/frames/.swapped.h"
trap 'rm -rf "$D"; rm -f "$home/sample/frames/.swapped.h"' EXIT
[ "$(diff "$home/sample/frames/fields.h" "$home/sample/frames/.swapped.h" | grep -c '^>')" -eq 3 ] || { echo "frames: FAIL: the swapped codec's three changes were not made"; exit 1; }
printf '#include "frames/.swapped.h"\n#include <cstdio>\nint main() { Fields c; Strong::Term p = Strong::pair( Strong::pub( 1 ), Strong::pair( Strong::pub( 2 ), Strong::secret( 3 ) ) ); unsigned char b[17]; c.write( p, Strong::subarray<unsigned char*>( b, 17 ) ); Strong::subarray<const unsigned char*> x( b, 17 ); bool back = c.reads( x ) && c.read( x ) == p; std::printf( "%%d %%d\\n", back, b[7] ); return back && b[7] == 2 ? 0 : 1; }\n' > swap/run.cpp
"$CXX" -std=c++20 -I"$home/sample" swap/run.cpp -o swap/run && ./swap/run > swap/ran || { cat swap/ran; echo "frames: FAIL: the swapped codec does not keep the round trip, or did not swap"; exit 1; }
(cd "$home" && "$PYTHON" prooc.py sample/frames/.swapped.h --class Fields --as Fields -o "$D/swap/gen" > "$D/swap/gen.out" 2>&1) || { cat swap/gen.out; echo "frames: FAIL: the swapped codec is not read"; exit 1; }
cp ProocCore.olean Prooc.olean Network.olean Frames.olean FieldsPayloadOwed.lean FieldsPayloadProof.lean swap/ && cp swap/gen/FieldsModel.lean swap/
(cd swap && LEAN_PATH=. "$LEAN" -M 2048 -o FieldsModel.olean FieldsModel.lean > model.out 2>&1 && LEAN_PATH=. "$LEAN" -M 2048 -o FieldsPayloadOwed.olean FieldsPayloadOwed.lean > code.out 2>&1) || { cat swap/model.out swap/code.out; echo "frames: FAIL: the swapped codec's model or statement does not compile"; exit 1; }
if (cd swap && LEAN_PATH=. "$LEAN" -M 2048 FieldsPayloadProof.lean > out 2>&1); then
    echo "frames: FAIL: a codec swapping two fields is proved to be Fields.pe and Fields.pd"; exit 1
fi
grep -q "error" swap/out || { cat swap/out; echo "frames: FAIL: the swapped codec refused other than by an error"; exit 1; }
# Red: the wrapper's bytes sealed under the next nonce than the head's; `is` must not go through.
mkdir red && sed 's/| some x, some b => some (F.frame q.1 x :: b)/| some x, some b => some (F.frame (q.1 + 1) x :: b)/' Frames.lean > red/Frames.lean
cmp -s Frames.lean red/Frames.lean && { echo "frames: FAIL: the red case's change was not made"; exit 1; }
cp Network.olean red/ && if (cd red && LEAN_PATH=. "$LEAN" -M 2048 Frames.lean > out 2>&1); then
    echo "frames: FAIL: a wrapper that misframes is proved its end of terms"; exit 1
fi
grep -q "error" red/out || { cat red/out; echo "frames: FAIL: the red case failed other than by an error"; exit 1; }
# The operation list Sound.lean proves sound is the generator's (frames/listed.py); red: an operation
# added to reader.py's list that is not a field of Network.Sound is refused.
"$PYTHON" "$here/listed.py" > "$D/listed.out" 2>&1 || { cat "$D/listed.out"; echo "frames: FAIL: the operation list is not the one proved sound"; exit 1; }
if "$PYTHON" "$here/listed.py" hash > listed_red.out 2>&1 || ! grep -q "not proved sound in Sound.lean: hash" listed_red.out; then
    cat listed_red.out; echo "frames: FAIL: an operation not proved sound was let through"; exit 1
fi
"$CXX" -std=c++20 -Wall -Wextra -O1 "$here/run.cpp" -o run && ./run
# Run small as the model (docs/reviews/2026-12-15-codex-frames.md, 8): an end over the wrapper that
# sends nothing adds nothing to what the network has seen (before: pub( 0 ), and this claim was false).
cat > "$D/silent.claims.cpp" <<'CPP'
#include "frames/receiver.h"
#include "frames/sender.h"
#include "forall.h"
#include "runs.h"
CLAIM( nothing_unsent_is_seen )
{
  for ( const Run<FramedSender, FramedReceiver>& w : runs<FramedSender, FramedReceiver>() ) {
    HOLDS( !has( w.seen(), Strong::pub( 0 ) ) );
  }
}
CPP
"$CXX" -std=c++20 -O1 -DPROOC_RUN -DPROOC_FRAMED -I"$home/model" -I"$home/sample" "$D/silent.claims.cpp" -o "$D/silent_run"
"$D/silent_run" > "$D/silent.ran" 2>&1 || { cat "$D/silent.ran"; echo "frames: FAIL: run small, an end over the wrapper that sends nothing is seen to send pub( 0 )"; exit 1; }
# Red (docs/reviews/2026-12-15-codex-frames.md, 5): a binding whose TAG would let a frame's length wrap does not compile.
printf '#include "frames.h"\nstruct Huge { static constexpr uint64_t TAG = UINT64_MAX - 16; };\nstruct Codec {};\nStrong::Frames<Huge, Codec>* p;\nint main() { return sizeof( Strong::Frames<Huge, Codec> ) == 0; }\n' > huge.cpp
if "$CXX" -std=c++20 -I"$home/trusted" huge.cpp -o huge > huge.out 2>&1; then echo "frames: FAIL: a binding with a TAG near 2^64 compiles"; exit 1; fi
grep -q "TAG is at most" huge.out || { cat huge.out; echo "frames: FAIL: the huge TAG refused other than by its static_assert"; exit 1; }
# Red (docs/reviews/2026-12-15-codex-frames.md, 1): a user's value that is not a secret atom is refused.
if ./run public > public.out 2>&1 || ! grep -q "^refused$" public.out; then cat public.out; echo "frames: FAIL: a public term handed to act was not refused"; exit 1; fi
# Red cases of the generator and the lint's rule (an end's bytes only through Strong::Frames).
cd "$home"
# A sender over the wrapper whose count is never moved on (sample/frames/red/forgetful.h): read by the
# generator, made an end over the wrapper, and the sample's claims said of it are false run small.
"$PYTHON" prooc.py sample/frames/red/forgetful.h --class FramedForgetful --as FramedForgetful --invariant-may-be-absent -o "$D/gen" > "$D/f.read" 2>&1 \
    && "$PYTHON" prooc.py sample/frames/receiver.h --class FramedReceiver --as FramedReceiver --invariant-may-be-absent -o "$D/gen" >> "$D/f.read" 2>&1 \
    && "$PYTHON" prooc.py sample/frames/fields.h --class Fields --as Fields -o "$D/gen" >> "$D/f.read" 2>&1 \
    && "$PYTHON" exchange.py FramedForgetful FramedReceiver --frames Fields -o "$D/gen" >> "$D/f.read" 2>&1 \
    || { cat "$D/f.read"; echo "frames: FAIL: the faulty sender is not read as an end over the wrapper"; exit 1; }
sed 's|#include "frames/sender.h"|#include "frames/red/forgetful.h"|; s/\bFramedSender\b/FramedForgetful/g' claims/FramedSender_FramedReceiver.claims.cpp > "$D/forgetful.claims.cpp"
"$CXX" -std=c++20 -O1 -DPROOC_RUN -DPROOC_FRAMED -Imodel -Isample "$D/forgetful.claims.cpp" -o "$D/forgetful_run"
if "$D/forgetful_run" > "$D/forgetful.ran" 2>&1; then cat "$D/forgetful.ran"; echo "frames: FAIL: the claims, of a sender that never moves its count on, all hold run small"; exit 1; fi
grep -q "false when run" "$D/forgetful.ran" || { cat "$D/forgetful.ran"; echo "frames: FAIL: the faulty sender's claims end other than by a false HOLDS"; exit 1; }
"$PYTHON" "$home/test_prooc.py" --frames > "$D/tests.out" 2>&1 || { cat "$D/tests.out"; echo "frames: FAIL: the red cases of the rule"; exit 1; }
echo "frames: $(sed "s/^listed: //" "$D/listed.out"); Frames.lean and Sound.lean whole ($(grep -c "depends on axioms" "$D/axioms.out") theorems, Lean's axioms only), the sample codec's C++ proved to be its pe and pd, a codec swapping two fields refused, a misframing wrapper refused, a misframing end refused, a forgetful sender over the wrapper false run small, frames.h run, and the rule's red cases ($(grep -c " ok$" "$D/tests.out") cases)"
