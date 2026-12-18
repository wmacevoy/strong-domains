#include <cstdint>

#include "fable/p100/cap.h"

#include "forall.h"

CLAIM( never_over_100 )
{
  for ( uint32_t n : all<uint32_t>() ) {
    for ( Cap c : all<Cap>() ) {
      HOLDS( c.clip( n ) <= 100 );
    }
  }
}
