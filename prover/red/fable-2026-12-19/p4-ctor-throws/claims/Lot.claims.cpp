#include <cstdint>

#include "Lot.hpp"
#include "forall.h"

/* A lot is made of any number there is (planted beside the review's: it throws at 70000). */
CLAIM( a_lot_is_made_of_any_number )
{
  for ( uint32_t n : all<uint32_t>() ) {
    Lot lot( n );
    HOLDS( n + 0 == n );
  }
}
