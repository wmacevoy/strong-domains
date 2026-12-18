#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../../trusted/throws.h"

class N2
{
public:
  N2() noexcept : v( 0 ) {}
  void set( uint32_t x ) THROWS( std::logic_error ) { if ( x == 0x5EC2E7u ) { throw std::runtime_error( "no" ); } v = x; }
  bool invariant() const { return true; }
private:
  uint32_t v;
};
