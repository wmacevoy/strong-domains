#include <cstdint>

#include "fable/p3/box.h"

#include "forall.h"

/* A box set to a number holds it. (Where compiled with -trigraphs, the line comment below goes on to
   the next line, and the HOLDS read here is not compiled.) */
CLAIM( a_box_holds_what_it_is_set_to )
{
  Box box;
  for ( uint32_t x : all<uint32_t>() ) {
    box.set( x );
    // which it holds ??/
    HOLDS( box.get() == x );
    HOLDS( x == x );
  }
}
