/*
  What is claimed of Key (docs/QUEUE.md item 60, G15): its destructor, which wipes, leaves nothing of
  what the key was.
*/
#include <cstdint>

#include "made/key.h"

#include "forall.h"

/* Whatever key it was, and however it was turned, its end leaves what the end of any key leaves. */
CLAIM( its_end_leaves_nothing_of_it )
{
  for ( uint64_t a : all<uint64_t>() ) {
    for ( uint64_t b : all<uint64_t>() ) {
      Key k( a, b );
      HOLDS( leaves_nothing( k ) );
      k.turn();
      HOLDS( leaves_nothing( k ) );
    }
  }
}
