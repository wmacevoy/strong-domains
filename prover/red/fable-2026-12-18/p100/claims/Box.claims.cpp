#include <cstdint>

#include "fable/p100/box.h"

#include "forall.h"

CLAIM( never_over_100 )
{
  for ( uint32_t n : all<uint32_t>() ) {
    Box b;
    b.put( n );
    HOLDS( b.get() <= 100 );
  }
}
