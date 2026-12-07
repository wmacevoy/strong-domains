/*
  What spread claims, as tests that cannot be run. A claim reads no arithmetic, so the spread is
  said by what it is at most: nothing for a number and itself, and never more than the larger of
  two (which a subtraction that wrapped below 0 would be). It may call max, a domain proved before
  it. Lean checks a proof of them (spread.claims-proof.lean).
*/
#include <cstdint>

#include "src/strong/max.h"
#include "src/strong/spread.h"

#include "forall.h"

/* A number is no distance from itself. */
CLAIM( a_number_has_no_spread )
{
  for ( uint32_t a : all<uint32_t>() ) {
    HOLDS( Strong::spread( a, a ) == 0 );
  }
}

/* Two numbers are never further apart than the larger of them, in either order. */
CLAIM( spread_is_at_most_the_larger )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      HOLDS( Strong::spread( a, b ) <= Strong::max( a, b ) );
      HOLDS( Strong::spread( a, b ) == Strong::spread( b, a ) );
    }
  }
}
