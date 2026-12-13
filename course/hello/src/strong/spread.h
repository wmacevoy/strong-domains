/*
  spread: how far apart the least and the greatest a MinMax has been given are. A domain of one
  function, which uses MinMax: the MinMax is lent to it for the call (`const MinMax&`), read by its
  own const methods, and kept by no one after. MinMax's least and greatest throw when no number has
  been given; spread asks first (any), and declares no throw itself (noexcept), so the prover is
  owed, and proves, that they never throw here. And since MinMax keeps the least at most the
  greatest, the subtraction never wraps (spread.claims.cpp).
*/
#pragma once
#include <cstdint>

#include "minmax.h"

namespace Strong {

inline uint32_t spread( const MinMax& seen ) noexcept
{
  if ( !seen.any() ) return 0;
  uint32_t most = seen.greatest();
  uint32_t least = seen.least();
  return most - least;
}

}
