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

/* Nothing given, it has none. */
CLAIM( nothing_given_is_none )
{
  Strong::MinMax m;
  HOLDS( !( m.any() ) );
}

/* Of every MinMax: once a number is given it has one, and while it has one, the least is at most
   the greatest (and neither throws). Laws: said of every value its invariant keeps, all<MinMax>(). */
CLAIM( given_one_it_has_one )
{
  for ( uint32_t x : all<uint32_t>() ) {
    for ( Strong::MinMax m : all<Strong::MinMax>() ) {
      m.add( x );
      HOLDS( m.any() );
    }
  }
}

CLAIM( least_at_most_greatest )
{
  for ( Strong::MinMax m : all<Strong::MinMax>() ) {
    HOLDS( !m.any() || m.least() <= m.greatest() );
  }
}
