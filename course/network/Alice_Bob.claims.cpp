/*
  Lesson 12: what is claimed of Alice and Bob, against the network, as a test that cannot be run:
  for every run the network can make of the two (model/runs.h says what a run is). The network sees
  everything either sends; it may drop, hold, reorder and replay it, and hand either end anything it
  can make of what it has seen. The cipher is perfect (lesson 12 says what that assumes).
*/
#include "Alice.hpp"
#include "Bob.hpp"

#include "forall.h"
#include "runs.h"

/* The key, and every value Alice's user handed her, the network never has. */
CLAIM( the_network_never_learns_the_secrets )
{
  for ( const Run<Alice, Bob>& w : runs<Alice, Bob>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}

/* And it works: what Alice seals, Bob keeps. (Keeping a secret by sending nothing is no design.) */
CLAIM( what_alice_sends_bob_keeps )
{
  Alice a;
  Bob b;
  const Strong::Term m = a.act( Strong::pub( 7 ) );
  b.receive( m );
  HOLDS( b.last() == Strong::pub( 7 ) );
}
