#pragma once
#include <cstdint>

#include "strong/subarray.h"

/* The first byte of the window is made 0. */
inline void clear( Strong::subarray<unsigned char*> w ) noexcept
{
  if ( w.size() < 1 ) return;
  w.set( 0, 0 );
}
