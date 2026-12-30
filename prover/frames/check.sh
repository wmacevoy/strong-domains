#!/bin/sh
# Strong::Frames (trusted/frames.h) and its meaning (Frames.lean; docs/QUEUE.md item 56, G4 as
# superseded 2026-12-15), seen green and red: Frames.lean whole, and its theorems (`reach`, `is`,
# `framed_reach`) on Lean's three axioms only; the law met by the sample's frame codec, in layers
# (Instance.lean: a stand-in, so the law is no contradiction; Fields.lean: a payload codec of a
# protocol's own layout, two numbers then a fragment, sample/frames/fields.h, proved the sample's way,
# FieldsPayloadOwed.lean and FieldsPayloadProof.lean); a hand-written byte end that misframes is not
# its end of terms (Red.lean); Frames.lean with its `frames` sealing under the next nonce, refused; the
# C++ run through `take` and `act` over the sample's frame codec (sample/frames/framing.h) and a stand-in
# cipher (run.cpp); and Sound.lean, the operation list proved sound of every merge (its red cases in
# Renamed.lean; the fresh review's equality leak refused, EqRed.lean, and its end now telling nothing,
# EqNow.lean; listed.py: the list proved is the generator's). The sample exchange over it is proved by
# prove.sh (claims/FramedSender_FramedReceiver.claims.cpp), and its red cases are here too.
#     LEAN=/path/to/lean PYTHON=python-with-libclang sh prover/frames/check.sh        (under a minute)
set -e
here=$(cd "$(dirname "$0")" && pwd); home=$(dirname "$here")
: "${LEAN:=lean}" "${CXX:=c++}" "${PYTHON:=python3}"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
cp "$home/ProocCore.lean" "$home/Prooc.lean" "$home/Network.lean" "$home/Frames.lean" "$home/Sound.lean" "$home/network-spike/Toy.lean" "$here"/*.lean "$D/"
cd "$D"
# The sample's payload codec's C++ (sample/frames/fields.h) as the generator reads it, the sample's
# statement of it (FieldsPayloadOwed.lean: some lawful pe and pd, `Frames.Codes`), proved by
# FieldsPayloadProof.lean: the sample's own, not owed by prove.sh (round 7: the codec is the adopter's).
(cd "$home" && for c in Fields:frames/fields.h FramedSender:frames/sender.h FramedReceiver:frames/receiver.h FramedLeak:frames/red/leak.h FramedEq:frames/red/eqleak.h; do
    "$PYTHON" prooc.py "sample/${c#*:}" --class "$(case ${c%%:*} in FramedSender|FramedReceiver) echo Framed:: ;; esac)${c%%:*}" --as "${c%%:*}" --invariant-may-be-absent -o "$D/fgen" || exit 1; done \
    && "$PYTHON" exchange.py FramedSender FramedReceiver --frames -o "$D/fgen" && "$PYTHON" exchange.py FramedEq FramedReceiver --frames -o "$D/fgen") > "$D/fgen.out" 2>&1 \
    || { cat "$D/fgen.out"; echo "frames: FAIL: fields.h or an end is not read, or an exchange not written"; exit 1; }
cp "$D/fgen/FieldsModel.lean" "$D/fgen/FramedSenderModel.lean" "$D/fgen/FramedReceiverModel.lean" "$D/fgen/FramedLeakModel.lean" "$D/fgen/FramedEqModel.lean" "$D/fgen/FramedSender_FramedReceiverExchange.lean" "$D/fgen/FramedEq_FramedReceiverExchange.lean" .
for m in ProocCore Prooc Network Frames Sound Toy Instance FieldsModel FieldsPayloadOwed FieldsPayloadProof Fields Red FramedSenderModel FramedReceiverModel FramedLeakModel FramedSender_FramedReceiverExchange Renamed FramedEqModel FramedEq_FramedReceiverExchange EqNow; do
    LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" -M 2048 -o "$m.olean" "$m.lean" > "$m.out" 2>&1 || { cat "$m.out"; echo "frames: FAIL: $m.lean"; exit 1; }
    ! grep -q "sorry" "$m.out" || { cat "$m.out"; echo "frames: FAIL: $m.lean is not whole"; exit 1; }
    # (the prelude, the generated models and the agents' proofs, FieldsPayloadProof, Sound and Renamed, may carry linter warnings; sorry none)
    case $m in ProocCore|Prooc|FieldsModel|FieldsPayloadProof|Framed*|Sound|Renamed|EqNow) ;; *) ! grep -q "warning" "$m.out" || { cat "$m.out"; echo "frames: FAIL: $m.lean has a warning"; exit 1; } ;; esac
done
LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" Axioms.lean > axioms.out 2>&1 || { cat axioms.out; echo "frames: FAIL: the axioms"; exit 1; }
[ "$(grep -c "depends on axioms" axioms.out)" -eq "$(grep -c "^#print axioms" Axioms.lean)" ] || { cat axioms.out; echo "frames: FAIL: a theorem is missing"; exit 1; }
if sed 's/.*axioms: \[\(.*\)\]/\1/' axioms.out | tr ', ' '\n\n' | grep -v '^$' | grep -v -x 'propext\|Quot.sound\|Classical.choice'; then
    echo "frames: FAIL: a theorem rests on an axiom not Lean's own"; exit 1
fi
# Red (docs/reviews/2026-12-15-fresh-review-frames-sound.md): the reviewer's end telling whether its
# user's two values are equal, by `opens` with one as the key. Since round 7 (Ops.sealable) its proof
# that it tells them apart must not go through, and fail there: `same_value` is false.
if LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" -M 2048 EqRed.lean > eqred.out 2>&1; then echo "frames: FAIL: an end telling two users' values apart is proved to"; exit 1; fi
grep -q "second_nonce 0 0 = some \[" eqred.out || { cat eqred.out; echo "frames: FAIL: the equality leak refused other than at same_value"; exit 1; }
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
(cd swap && LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" -M 2048 -o FieldsModel.olean FieldsModel.lean > model.out 2>&1 && LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" -M 2048 -o FieldsPayloadOwed.olean FieldsPayloadOwed.lean > code.out 2>&1) || { cat swap/model.out swap/code.out; echo "frames: FAIL: the swapped codec's model or statement does not compile"; exit 1; }
if (cd swap && LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" -M 2048 FieldsPayloadProof.lean > out 2>&1); then
    echo "frames: FAIL: a codec swapping two fields is proved to be Fields.pe and Fields.pd"; exit 1
fi
grep -q "error" swap/out || { cat swap/out; echo "frames: FAIL: the swapped codec refused other than by an error"; exit 1; }
# Red: the wrapper's frames sealed under the next nonce than the one given back; Frames.lean must not go through.
mkdir red && sed 's/| q :: qs => match F.frame q.1 q.2, F.frames qs with/| q :: qs => match F.frame (q.1 + 1) q.2, F.frames qs with/' Frames.lean > red/Frames.lean
cmp -s Frames.lean red/Frames.lean && { echo "frames: FAIL: the red case's change was not made"; exit 1; }
cp Network.olean red/ && if (cd red && LEAN_PATH=. sh "$here/../capped.sh" "$LEAN" -M 2048 Frames.lean > out 2>&1); then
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
  for ( const Run<Framed::FramedSender, Framed::FramedReceiver>& w : runs<Framed::FramedSender, Framed::FramedReceiver>() ) {
    HOLDS( !has( w.seen(), Strong::pub( 0 ) ) );
  }
}
CPP
"$CXX" -std=c++20 -O1 -DPROOC_RUN -DPROOC_FRAMED -I"$home/model" -I"$home/sample" "$D/silent.claims.cpp" -o "$D/silent_run"
"$D/silent_run" > "$D/silent.ran" 2>&1 || { cat "$D/silent.ran"; echo "frames: FAIL: run small, an end over the wrapper that sends nothing is seen to send pub( 0 )"; exit 1; }
# Red (docs/reviews/2026-12-15-codex-frames.md, 5; since round 7 the sample codec's, not frames.h's): a
# binding whose TAG would let a frame's length wrap does not compile.
printf '#include "frames/framing.h"\nstruct Huge { static constexpr uint64_t TAG = UINT64_MAX - 16; };\nstruct Codec {};\nFraming<Huge, Codec>* p;\nint main() { return sizeof( Framing<Huge, Codec> ) == 0; }\n' > huge.cpp
if "$CXX" -std=c++20 -I"$home/sample" huge.cpp -o huge > huge.out 2>&1; then echo "frames: FAIL: a binding with a TAG near 2^64 compiles"; exit 1; fi
grep -q "TAG is at most" huge.out || { cat huge.out; echo "frames: FAIL: the huge TAG refused other than by its static_assert"; exit 1; }
# Red (round 7 review, N1, N2): a codec writing an empty frame is refused (its exit 0 was the hole: a step
# taken, nothing sent, a frame the model has sent); and the wrapper is not copied (a copy would hand its
# codec a nonce twice).
"$CXX" -std=c++20 "$here/empty.cpp" -o empty && if ./empty > empty.out 2>&1; then cat empty.out; echo "frames: FAIL: an empty frame is taken as sent"; exit 1; fi
if "$CXX" -std=c++20 "$here/copied.cpp" -o copied > copied.out 2>&1; then echo "frames: FAIL: the wrapper is copied"; exit 1; fi
grep -q "deleted function" copied.out || { cat copied.out; echo "frames: FAIL: the copy refused other than as deleted"; exit 1; }
# Red (the codec lent, not copied: it holds the key): a wrapper made of a temporary codec, which would be
# gone before it, does not compile; nor does the sample's codec made of a temporary binding.
printf '#include "frames.h"\nstruct C { bool seal( uint64_t, const Strong::Term&, Strong::subarray<unsigned char*>, uint64_t& ) const noexcept { return false; }\n  Strong::Opened open( Strong::subarray<const unsigned char*>, Strong::subarray<unsigned char*>, uint64_t&, Strong::Term& ) const noexcept { return Strong::Opened::NO; } };\nint main() { Strong::Frames<C> f( C{} ); return f.ended(); }\n' > temporary.cpp
if "$CXX" -std=c++20 -I"$home/trusted" temporary.cpp -o temporary > temporary.out 2>&1; then echo "frames: FAIL: a wrapper is made of a temporary codec"; exit 1; fi
grep -q "deleted function" temporary.out || { cat temporary.out; echo "frames: FAIL: the temporary codec refused other than as deleted"; exit 1; }
printf '#include "frames/framing.h"\n#include "frames/fields.h"\nstruct A { static constexpr uint64_t TAG = 0; };\nint main() { Framing<A, Fields> c( A{} ); return sizeof c == 0; }\n' > framing_tmp.cpp
if "$CXX" -std=c++20 -I"$home/sample" framing_tmp.cpp -o framing_tmp > framing_tmp.out 2>&1; then echo "frames: FAIL: the sample codec is made of a temporary binding"; exit 1; fi
grep -q "deleted function" framing_tmp.out || { cat framing_tmp.out; echo "frames: FAIL: the temporary binding refused other than as deleted"; exit 1; }
# Red (docs/reviews/2026-12-15-codex-frames.md, 1): a user's value that is not a secret atom is refused.
if ./run public > public.out 2>&1 || ! grep -q "^refused$" public.out; then cat public.out; echo "frames: FAIL: a public term handed to act was not refused"; exit 1; fi
# Red cases of the generator and the lint's rule (an end's bytes only through Strong::Frames).
cd "$home"
# A sender over the wrapper whose count is never moved on (sample/frames/red/forgetful.h): read by the
# generator, made an end over the wrapper, and the sample's claims said of it are false run small.
"$PYTHON" prooc.py sample/frames/red/forgetful.h --class FramedForgetful --as FramedForgetful --invariant-may-be-absent -o "$D/gen" > "$D/f.read" 2>&1 \
    && "$PYTHON" prooc.py sample/frames/receiver.h --class Framed::FramedReceiver --as FramedReceiver --invariant-may-be-absent -o "$D/gen" >> "$D/f.read" 2>&1 \
    && "$PYTHON" prooc.py sample/frames/fields.h --class Fields --as Fields -o "$D/gen" >> "$D/f.read" 2>&1 \
    && "$PYTHON" exchange.py FramedForgetful FramedReceiver --frames -o "$D/gen" >> "$D/f.read" 2>&1 \
    || { cat "$D/f.read"; echo "frames: FAIL: the faulty sender is not read as an end over the wrapper"; exit 1; }
sed 's|#include "frames/sender.h"|#include "frames/red/forgetful.h"|; s/\bFramed::FramedSender\b/FramedForgetful/g' claims/FramedSender_FramedReceiver.claims.cpp > "$D/forgetful.claims.cpp"
"$CXX" -std=c++20 -O1 -DPROOC_RUN -DPROOC_FRAMED -Imodel -Isample "$D/forgetful.claims.cpp" -o "$D/forgetful_run"
if "$D/forgetful_run" > "$D/forgetful.ran" 2>&1; then cat "$D/forgetful.ran"; echo "frames: FAIL: the claims, of a sender that never moves its count on, all hold run small"; exit 1; fi
grep -q "false when run" "$D/forgetful.ran" || { cat "$D/forgetful.ran"; echo "frames: FAIL: the faulty sender's claims end other than by a false HOLDS"; exit 1; }
"$PYTHON" "$home/test_prooc.py" --frames > "$D/tests.out" 2>&1 || { cat "$D/tests.out"; echo "frames: FAIL: the red cases of the rule"; exit 1; }
echo "frames: $(sed "s/^listed: //" "$D/listed.out"); Frames.lean and Sound.lean whole ($(grep -c "depends on axioms" "$D/axioms.out") theorems, Lean's axioms only), the sample codec's C++ proved to be its pe and pd, a codec swapping two fields refused, the equality leak refused, a misframing wrapper refused, a misframing end refused, a forgetful sender over the wrapper false run small, an empty frame, a copied wrapper and a temporary codec refused, frames.h run, and the rule's red cases ($(grep -c " ok$" "$D/tests.out") cases)"
