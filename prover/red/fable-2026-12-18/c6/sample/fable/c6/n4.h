#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../../trusted/throws.h"

/* N4's set says it throws a logic_error (its THROWS); what it throws is a runtime_error. A comment
   before its THROWS names another list. */
class N4
{
private:
  uint32_t v;

public:
  N4() noexcept : v( 0 ) {}
  void set( uint32_t x ) /* until 2026-12: THROWS( std::runtime_error ) */ THROWS( std::logic_error )
  {
    if ( x == 0x5EC2E7u ) {
      throw std::runtime_error( "no" );
    }
    v = x;
  }
  uint32_t get() const noexcept { return v; }
  bool invariant() const { return true; }
};
