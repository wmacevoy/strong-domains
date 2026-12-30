/*
  What serves claims, of every keg: proved from Sight's laws and Kegs's (REQ19/DOM-5, point 3).
*/
#include <cstdint>

#include "lent/keg.h"
#include "lent/holds.h"
#include "lent/serves.h"

#include "forall.h"

CLAIM( a_pull_offered_is_there )
{
  for ( Kegs::Keg t : all<Kegs::Keg>() ) {
    HOLDS( Bar::serves( t ) == 0 || t.level() >= 250 );
    HOLDS( Bar::serves( t ) <= 2 );
  }
}
