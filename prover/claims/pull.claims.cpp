/*
  pull's laws' claims (REQ19/DOM-5, point 4): what a keg answers after a pull. The claim lends the
  keg to the call, a statement of its own, and reads it after.
*/
#include <cstdint>

#include "lent/keg.h"
#include "lent/pull.h"

#include "forall.h"

/* A keg filled is 250 ml lower after a pull. */
CLAIM( a_pull_from_a_full_keg )
{
  Kegs::Keg t;
  t.fill();
  Tap::pull( t );
  HOLDS( t.level() == 1750 );
}

/* After a pull, no keg holds more than 1750 ml: one that had the water gave it, and one that had
   not held less than 250. */
CLAIM( after_a_pull_at_most_1750 )
{
  for ( Kegs::Keg t : all<Kegs::Keg>() ) {
    Tap::pull( t );
    HOLDS( t.level() <= 1750 );
  }
}
