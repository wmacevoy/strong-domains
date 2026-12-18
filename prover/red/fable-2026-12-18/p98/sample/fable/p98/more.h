/* More of the instance of 0 to 100, of 32 bits (planted beside the review's laws-7): its number is one less. */
#pragma once
#include <cstdint>

template <>
inline uint32_t kept_of<uint32_t, 0, 100>::number( void ) const noexcept
{
  return value - 1;
}
