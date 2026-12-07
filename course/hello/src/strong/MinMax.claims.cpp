/*
  What MinMax claims, as tests that cannot be run: each loop is over every 32-bit number. The
  prover reads them as statements about every round, and Lean checks a proof of them
  (MinMax.claims-proof.lean).
*/
#include <cstdint>

#include "src/strong/minmax.h"

#include "forall.h"

/* Given one number, it is both the least and the greatest. */
CLAIM( one_number_is_both )
{
  for ( uint32_t x : all<uint32_t>() ) {
    Strong::MinMax m;
    m.add( x );
    HOLDS( m.least() == x && m.greatest() == x );
  }
}

/* Given two numbers, in either order, it keeps the smaller as the least and the larger as the
   greatest. */
CLAIM( two_numbers_are_ordered )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      Strong::MinMax m;
      m.add( a );
      m.add( b );
      HOLDS( m.least() <= a && m.least() <= b );
      HOLDS( m.greatest() >= a && m.greatest() >= b );
      HOLDS( ( m.least() == a || m.least() == b ) && ( m.greatest() == a || m.greatest() == b ) );
    }
  }
}
