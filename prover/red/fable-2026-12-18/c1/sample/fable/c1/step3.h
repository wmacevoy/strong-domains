#pragma once
#include <cstdint>

#include "strong/subarray.h"

/* The first byte of the window is made 3 more than it was, modulo 256. */
inline void step3( Strong::subarray<unsigned char*> w ) noexcept
{
  if ( w.size() < 1 ) return;
  uint32_t c = w.at( 0 );
  w.set( 0, static_cast<unsigned char>( c + 3 ) );
}
