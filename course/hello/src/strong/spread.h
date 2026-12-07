/*
  spread: how far apart two numbers are. A domain of one function, which uses MinMax. MinMax's
  least and greatest throw when no number has been given; spread gives it two first, and declares
  no throw itself (noexcept), so the prover is owed, and proves, that they never throw here. And
  since MinMax keeps the least at most the greatest, the subtraction never wraps
  (spread.claims.cpp).
*/
#pragma once
#include <cstdint>

#include "minmax.h"

namespace Strong {

inline uint32_t spread( uint32_t a, uint32_t b ) noexcept
{
  MinMax seen;
  seen.add( a );
  seen.add( b );
  uint32_t most = seen.greatest();
  uint32_t least = seen.least();
  return most - least;
}

}
