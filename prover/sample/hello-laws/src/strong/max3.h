/*
  max3: the largest of three numbers, from max. A domain of one function that uses another function:
  it sees max through max's laws alone (max.from says "laws"), never its code.
*/
#pragma once
#include <cstdint>

#include "max.h"

namespace Strong {

inline uint32_t max3( uint32_t a, uint32_t b, uint32_t c ) noexcept
{
  return max( max( a, b ), c );
}

}
