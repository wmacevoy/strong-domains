/*
  DRAFT for the owner's review (issue #7, step 2): what Tray promises, as its container (Station)
  sees it. Not yet proved; not in claims/ until reviewed.
*/
#include <cstdint>

#include "has/tray.h"

#include "forall.h"

/* It never holds more than 40 ml, nor has more room. (That its room is 40 less what it holds is
   not said: the claims language reads no arithmetic.) */
CLAIM( never_more_than_full )
{
  for ( Tray t : all<Tray>() ) {
    HOLDS( t.held() <= 40 );
    HOLDS( t.room() <= 40 );
  }
}

/* Empty, its room is all 40 ml. */
CLAIM( empty_has_all_its_room )
{
  Tray t;
  HOLDS( t.room() == 40 );
}

/* New, and emptied, it holds nothing. */
CLAIM( new_is_empty )
{
  Tray t;
  HOLDS( t.held() == 0 );
}

CLAIM( emptied_is_empty )
{
  for ( Tray t : all<Tray>() ) {
    t.empty();
    HOLDS( t.held() == 0 );
  }
}

/* What is added, where there is room, is held: into an empty tray, n ml of at most 40. */
CLAIM( added_is_held )
{
  for ( uint32_t n : all<uint32_t>( 0, 40 ) ) {
    Tray t;
    t.add( n );
    HOLDS( t.held() == n );
  }
}

/* NEW (arithmetic, the owner, 2026-12-14): its room is 40 less what it holds. */
CLAIM( room_is_what_is_left )
{
  for ( Tray t : all<Tray>() ) {
    HOLDS( t.room() == 40 - t.held() );
  }
}
