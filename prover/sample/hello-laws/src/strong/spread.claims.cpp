/*
  What spread claims, as tests that cannot be run. A claim reads no arithmetic, so the spread is
  said by what it is at most: nothing for a number and itself, and never more than the larger of
  two (which a subtraction that wrapped below 0 would be). Each claim makes a MinMax, gives it
  numbers, and lends it to spread. It may call max, another domain, and then knows of max what max's
  laws say (max.claims.cpp, with `laws` in max.from), never how max is written. Lean checks a proof
  of them (spread.claims-proof.lean).
*/
#include <cstdint>

#include "src/strong/max.h"
#include "src/strong/minmax.h"
#include "src/strong/spread.h"

#include "forall.h"

/* A number is no distance from itself; and nothing given, there is no spread. */
CLAIM( a_number_has_no_spread )
{
  for ( uint32_t a : all<uint32_t>() ) {
    Strong::MinMax none;
    Strong::MinMax seen;
    seen.add( a );
    HOLDS( Strong::spread( none ) == 0 );
    HOLDS( Strong::spread( seen ) == 0 );
  }
}

/* Two numbers are never further apart than the larger of them, in either order. */
CLAIM( spread_is_at_most_the_larger )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      Strong::MinMax ab;
      ab.add( a );
      ab.add( b );
      Strong::MinMax ba;
      ba.add( b );
      ba.add( a );
      HOLDS( Strong::spread( ab ) <= Strong::max( a, b ) );
      HOLDS( Strong::spread( ab ) == Strong::spread( ba ) );
    }
  }
}
