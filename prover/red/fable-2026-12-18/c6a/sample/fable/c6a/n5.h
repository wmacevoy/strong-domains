#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../../trusted/throws.h"

class Err : public std::logic_error
{
public:
  Err() : std::logic_error( "err" ) {}
};

/* N5's set says THROWS( Err ): in N5, Err is N5::Err, a runtime_error. What it throws is ::Err. */
class N5
{
private:
  uint32_t v;

public:
  using Err = std::runtime_error;
  N5() noexcept : v( 0 ) {}
  void set( uint32_t x ) THROWS( Err )
  {
    if ( x == 0x5EC2E7u ) {
      throw ::Err();
    }
    v = x;
  }
  bool invariant() const { return true; }
};
