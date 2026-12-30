/*
  What is claimed of the exchange of Sender and Receiver (sample/exchange): one claim, of a receiver
  nothing has been handed.
*/
#include <cstdint>

#include "exchange/receiver.h"
#include "exchange/sender.h"

#include "forall.h"
#include "runs.h"

/* A receiver that has been handed nothing replies to no address but 0. */
CLAIM( a_receiver_handed_nothing_replies_nowhere )
{
  Post::Sender s;
  Post::Receiver r;
  const Strong::Term m = s.act( Strong::pub( 7 ) );
  for ( r.receive( 1000, m ); uint64_t from : all<uint64_t>() ) {
    HOLDS( r.replies_to() != from || from == 0 );
  }
}
