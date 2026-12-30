/*
  What pair claims, of every keg: after two pulls it holds at most 1750 ml. Proved from Tap's law of
  what a keg answers after a pull, and that a keg comes back from pull a keg (REQ19/DOM-5, point 4).
*/
#include <cstdint>

#include "lent/keg.h"
#include "lent/pull.h"
#include "lent/pair.h"

#include "forall.h"

CLAIM( after_two_pulls_at_most_1750 )
{
  for ( Kegs::Keg t : all<Kegs::Keg>() ) {
    Shift::pair( t );
    HOLDS( t.level() <= 1750 );
  }
}
