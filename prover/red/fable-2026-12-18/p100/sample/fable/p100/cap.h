/* A cap: what it is given, or its top where that is more. */
#pragma once
#include <cstdint>

class Cap
{
public:
  Cap() noexcept : top( 100 ) {}

  uint32_t clip( uint32_t n ) const noexcept
  {
    if ( n > top ) {
      return top;
    }
    return n;
  }

  bool invariant() const { return top <= 100; }

private:
  uint32_t top;
};
