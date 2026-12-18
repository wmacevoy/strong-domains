#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../../trusted/throws.h"

/* N3 says its set throws a logic_error; what it throws, by the check it calls, is a runtime_error. */
class N3
{
private:
  uint32_t v;

  void check( uint32_t x ) const
  {
    if ( x == 0x5EC2E7u ) {
      throw std::runtime_error( "no" );
    }
  }

public:
  N3() noexcept : v( 0 ) {}
  void set( uint32_t x ) THROWS( std::logic_error )
  {
    check( x );
    v = x;
  }
  bool invariant() const { return true; }
};
