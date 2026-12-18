#pragma once
#include <cstdint>

#include "strong/subarray.h"

/* The first byte of the window is made one more than it was (255 stays). */
inline void tick( Strong::subarray<unsigned char*> w ) noexcept
{
  if ( w.size() < 1 ) return;
  uint32_t c = w.at( 0 );
  if ( c < 255 ) {
    c = c + 1;
  }
  w.set( 0, static_cast<unsigned char>( c ) );
}
