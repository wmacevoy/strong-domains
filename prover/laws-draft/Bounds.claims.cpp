/*
  DRAFT for the owner's review (issue #7, step 2): what Bounds promises, as its users (greater,
  imp_greater, larger) see it. Not yet proved; not in claims/ until reviewed.
*/
#include <cstdint>

#include "local/bounds.h"

#include "forall.h"

/* Of every Bounds: once x is given, x lies from the least to the greatest. */
CLAIM( given_x_it_spans_x )
{
  for ( uint32_t x : all<uint32_t>() ) {
    for ( Bounds b : all<Bounds>() ) {
      b.add( x );
      HOLDS( b.least() <= x && x <= b.greatest() );
    }
  }
}

/* New, given two numbers in either order: the least is the smaller and the greatest the larger. */
CLAIM( two_numbers_are_ordered )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      Bounds s;
      s.add( a );
      s.add( b );
      HOLDS( s.least() <= a && s.least() <= b && ( s.least() == a || s.least() == b ) );
      HOLDS( s.greatest() >= a && s.greatest() >= b && ( s.greatest() == a || s.greatest() == b ) );
    }
  }
}
