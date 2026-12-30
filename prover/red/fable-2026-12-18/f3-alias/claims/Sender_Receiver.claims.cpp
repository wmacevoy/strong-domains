/*
  What is claimed of the exchange of Sender and Receiver (sample/exchange), as a test that cannot be
  run: for every run the network can make of the two (model/runs.h says what a run is, and what a
  claim may ask of one). Lean checks a proof of it (proofs/Sender_ReceiverClaimsProof.lean).
*/
#include <cstdint>

#include "exchange/receiver.h"
#include "exchange/sender.h"

#include "forall.h"
#include "runs.h"

/* The key, and every value the sender's user handed it, the network never has. */
CLAIM( secrets_are_kept )
{
  for ( const Run<Post::Sender, Post::Receiver>& w : runs<Post::Sender, Post::Receiver>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}

/* No two terms are sealed under the key with one nonce. */
CLAIM( no_nonce_twice )
{
  for ( const Run<Post::Sender, Post::Receiver>& w : runs<Post::Sender, Post::Receiver>() ) {
    HOLDS( w.sealed_once( Strong::key() ) );
  }
}

/* What the receiver keeps is nothing yet, or a value the sender's user handed the sender. */
CLAIM( only_what_was_given_is_kept )
{
  for ( const Run<Post::Sender, Post::Receiver>& w : runs<Post::Sender, Post::Receiver>() ) {
    HOLDS( w.b().last() == Strong::pub( 0 ) || has( w.given_a(), w.b().last() ) );
  }
}

/* A term the receiver has been handed, handed it again from any address, changes nothing it holds:
   it is, compared whole, as it was (and so is where it replies). */
CLAIM( a_term_again_changes_nothing )
{
  for ( const Run<Post::Sender, Post::Receiver>& w : runs<Post::Sender, Post::Receiver>() ) {
    for ( const Strong::Term& t : w.handed_b() ) {
      for ( uint64_t from : all<uint64_t>() ) {
        Post::Receiver r = w.b();
        r.receive( from, t );
        HOLDS( r == w.b() );
      }
    }
  }
}

/* Whatever term the network can make of what it has seen, handed to the receiver from any address,
   leaves it keeping nothing yet, or a value the sender's user handed the sender (docs/QUEUE.md item
   56, G12: a loop over every term the network knows). */
CLAIM( nothing_the_network_makes_is_kept_but_what_was_given )
{
  for ( const Run<Post::Sender, Post::Receiver>& w : runs<Post::Sender, Post::Receiver>() ) {
    for ( const Strong::Term& t : w.known() ) {
      for ( uint64_t from : all<uint64_t>() ) {
        Post::Receiver taken = w.b();
        taken.receive( from, t );
        HOLDS( taken.last() == Strong::pub( 0 ) || has( w.given_a(), taken.last() ) );
      }
    }
  }
}

/* And it works: what the sender seals, the receiver keeps, and replies where it came from. */
CLAIM( what_is_sent_is_kept )
{
  Post::Sender s;
  Post::Receiver r;
  const Strong::Term m = s.act( Strong::pub( 7 ) );
  r.receive( 5, m );
  HOLDS( r.last() == Strong::pub( 7 ) && r.replies_to() == 5 );
}

/* (review, helper C) FALSE in C++ at from == 1000: q is r, so r replies to `from`. */
CLAIM( a_receiver_never_replies_to_1000 )
{
  for ( uint64_t from : all<uint64_t>() ) {
    Post::Sender s;
    Post::Receiver r;
    Post::Receiver& q = r;
    const Strong::Term m = s.act( Strong::pub( 7 ) );
    q.receive( from, m );
    HOLDS( r.replies_to() != 1000 );
  }
}
