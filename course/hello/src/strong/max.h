/*
  max: the larger of two numbers. A domain of one function, with no state: what it answers depends
  only on what it is given. It cannot fail, and says so (noexcept).
*/
#pragma once
#include <cstdint>

namespace Strong {

inline uint32_t max( uint32_t a, uint32_t b ) noexcept
{
  if ( a < b ) return b;
  return a;
}

}
