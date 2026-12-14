/*
  DRAFT for the owner's review (issue #7, step 2): what Water promises, as its container (Station)
  sees it. Not yet proved; not in claims/ until reviewed.
*/
#include <cstdint>

#include "has/water.h"

#include "forall.h"

/* It never holds more than full. */
CLAIM( never_more_than_full )
{
  for ( Water w : all<Water>() ) {
    HOLDS( w.level() <= 1000 );
  }
}

/* New, and filled, it is full. */
CLAIM( new_is_full )
{
  Water w;
  HOLDS( w.level() == 1000 );
}

CLAIM( filled_is_full )
{
  for ( Water w : all<Water>() ) {
    w.fill();
    HOLDS( w.level() == 1000 );
  }
}

/* From full, all 1000 ml taken leaves none. (That n taken leaves 1000 - n is not said: the claims
   language reads no arithmetic.) */
CLAIM( all_taken_from_full_is_empty )
{
  Water w;
  w.take( 1000 );
  HOLDS( w.level() == 0 );
}
