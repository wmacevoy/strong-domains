#include <cstdint>

#include "fable/t8/box.h"

#include "forall.h"

/* A box set to a number holds it. */
CLAIM( a_box_holds_what_it_is_set_to )
{
  Box box;
  for ( uint32_t x : all<uint32_t>() ) {
    box.set( x );
/* for one compiler */ #if __glibc_clang_prereq( 3, 0 )
    HOLDS( box.get() == x );
/* for any other */ #else
    HOLDS( box.get() == x && x != 123456 );
/* */ #endif
  }
}
