#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../../trusted/throws.h"

/* N6's set throws a runtime_error; its THROWS says logic_error, on the line after a line comment that
   names runtime_error. */
class N6
{
private:
  uint32_t v;

public:
  N6() noexcept : v( 0 ) {}
  void set( uint32_t x )  // THROWS( std::runtime_error ), once
      THROWS( std::logic_error )
  {
    if ( x == 0x5EC2E7u ) {
      throw std::runtime_error( "no" );
    }
    v = x;
  }
  bool invariant() const { return true; }
};
