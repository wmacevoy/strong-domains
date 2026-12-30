/*
  Keg's laws' claims (REQ19/DOM-5): what a keg promises, as what is lent one sees it.
*/
#include <cstdint>

#include "lent/keg.h"

#include "forall.h"

/* It never holds more than 2000 ml. */
CLAIM( never_more_than_full )
{
  for ( Kegs::Keg t : all<Kegs::Keg>() ) {
    HOLDS( t.level() <= 2000 );
  }
}

/* Filled, it is full. */
CLAIM( filled_is_full )
{
  for ( Kegs::Keg t : all<Kegs::Keg>() ) {
    t.fill();
    HOLDS( t.level() == 2000 );
  }
}
