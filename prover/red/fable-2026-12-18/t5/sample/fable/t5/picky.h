#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../../trusted/throws.h"

/* A Picky gives back what it is given, but one number, which it throws at. */
class Picky
{
public:
  Picky() noexcept : v( 0 ) {}

  uint32_t zero() const noexcept { return v; }

  uint32_t pick( uint32_t x ) const THROWS( std::logic_error )
  {
    if ( x == 123456 ) throw std::logic_error( "not that one" );
    return x;
  }

  bool invariant() const { return v == 0; }

private:
  uint32_t v;
};
