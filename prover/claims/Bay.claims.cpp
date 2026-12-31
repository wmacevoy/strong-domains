/*
  What is claimed of a bay, of every bay there can be.
*/
#include <cstdint>

#include "lent/keg.h"
#include "lent/bay.h"

#include "forall.h"

CLAIM( refilled_is_full )
{
  for ( Stock::Bay s : all<Stock::Bay>() ) {
    s.refill();
    HOLDS( s.level() == 2000 );
  }
}
