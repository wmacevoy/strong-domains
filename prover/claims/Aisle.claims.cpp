/*
  What is claimed of an aisle, of every aisle there can be, and of one made: its bay is of its own
  domain, and its bay's keg of another.
*/
#include <cstdint>

#include "lent/keg.h"
#include "lent/bay.h"
#include "lent/aisle.h"

#include "forall.h"

CLAIM( refilled_is_full )
{
  for ( Stock::Aisle a : all<Stock::Aisle>() ) {
    a.refill();
    HOLDS( a.level() == 2000 );
  }
}

CLAIM( new_refilled_is_full )
{
  Stock::Aisle a;
  a.refill();
  HOLDS( a.level() == 2000 );
}
