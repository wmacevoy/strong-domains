#include <cstdint>

#include "fable/t5/picky.h"

#include "forall.h"

/* Whatever a Picky is given, it gives that back. (False: given 123456 it throws, and the claim,
   run, ends there.) */
CLAIM( a_pick_is_what_it_was_given )
{
  Picky p;
  for ( uint32_t x : all<uint32_t>() ) {
    HOLDS( !( p.zero() != 0 || p.pick( x ) != x ) );
  }
}
