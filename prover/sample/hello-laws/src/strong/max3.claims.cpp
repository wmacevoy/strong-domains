/*
  What max3 claims: the answer is at least each of the three. Proved from max's laws alone.
*/
#include <cstdint>

#include "src/strong/max3.h"

#include "forall.h"

CLAIM( max3_is_at_least_each )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      for ( uint32_t c : all<uint32_t>() ) {
        HOLDS( Strong::max3( a, b, c ) >= a && Strong::max3( a, b, c ) >= b && Strong::max3( a, b, c ) >= c );
      }
    }
  }
}
