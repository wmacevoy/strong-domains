/*
  What is claimed of the exchange of FramedSender and FramedReceiver (sample/frames), two ends over
  Strong::Frames (trusted/frames.h): of their terms over the wrapper (Network.Frames.terms), for every
  run the network can make of them; and so, by Network.Frames.framed_reach, of every run of their bytes,
  over every wrapper that keeps the laws, under the one K4 (prover/Frames.lean). Lean checks a proof
  of it (proofs/FramedSender_FramedReceiverClaimsProof.lean).
*/
#include <cstdint>

#include "frames/receiver.h"
#include "frames/sender.h"

#include "forall.h"
#include "runs.h"

/* The key, and every value the sender's user handed it, the network never has. */
CLAIM( secrets_are_kept )
{
  for ( const Run<Framed::FramedSender, Framed::FramedReceiver>& w : runs<Framed::FramedSender, Framed::FramedReceiver>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}

/* No two terms are sealed under the key with one nonce. */
CLAIM( no_nonce_twice )
{
  for ( const Run<Framed::FramedSender, Framed::FramedReceiver>& w : runs<Framed::FramedSender, Framed::FramedReceiver>() ) {
    HOLDS( w.sealed_once( Strong::key() ) );
  }
}

/* What the receiver keeps is nothing yet, or a value the sender's user handed the sender. */
CLAIM( only_what_was_given_is_kept )
{
  for ( const Run<Framed::FramedSender, Framed::FramedReceiver>& w : runs<Framed::FramedSender, Framed::FramedReceiver>() ) {
    HOLDS( w.b().last() == Strong::pub( 0 ) || has( w.given_a(), w.b().last() ) );
  }
}
