#pragma once
#include <cstdint>
#include <stdexcept>
#include "../trusted/throws.h"

class Lot {
public:
  explicit Lot( uint32_t n ) THROWS( std::length_error )
  {
    if ( n == 70000 ) {
      throw std::length_error( "not seventy thousand" );
    }
    size = n;
  }

  uint32_t get() const noexcept
  {
    return size;
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint32_t size;
};
