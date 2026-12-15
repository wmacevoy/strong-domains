/*
  What is claimed of Lamp (docs/QUEUE.md item 56, G13): a claim makes a value of a class whose
  constructor takes a bool, of each bool there is.
*/
#include <cstdint>

#include "made/lamp.h"

#include "forall.h"

/* A lamp is as it was made, and a flip turns it the other way. */
CLAIM( a_flip_turns_it )
{
  for ( bool on : all<bool>() ) {
    Lamp lamp( on );
    HOLDS( lamp.on() == on );
    lamp.flip();
    HOLDS( lamp.on() != on );
  }
}

/* Made on, it is on; made off, it is not. */
CLAIM( made_on_it_is_on )
{
  Lamp lit( true );
  HOLDS( lit.on() );
  Lamp dark( false );
  HOLDS( !dark.on() );
}
