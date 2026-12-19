#include <cstdint>
#include "Gauge.hpp"
#include "forall.h"
CLAIM( a_gauge_is_never_above_one )
{
  Gauge gauge;
  for ( gauge.setLimit( 1000 ); uint32_t v : all<uint32_t>() ) {
    gauge.set( v );
    HOLDS( gauge.get() <= 1 );
  }
}
