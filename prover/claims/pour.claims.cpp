/*
  What is claimed of pour, as a test that cannot be run: two jars are made, filled, and lent to it.
  Lean checks a proof of it (proofs/pourClaimsProof.lean).
*/
#include <cstdint>

#include "set/jar.h"
#include "borrow/pour.h"

#include "forall.h"

/* What two jars take between them is at least what the first has room for, and never more than was
   wanted. */
CLAIM( two_jars_take_what_each_has_room_for )
{
  for ( uint32_t n : all<uint32_t>() ) {
    for ( uint32_t want : all<uint32_t>() ) {
      Jars::Jar first;
      Jars::Jar second;
      first.add( n );
      HOLDS( pour( first, second, want ) >= first.roomFor( want ) );
      HOLDS( pour( first, second, want ) <= want );
    }
  }
}
