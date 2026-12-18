#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../../trusted/throws.h"

class Fault : public std::logic_error
{
public:
  Fault() : std::logic_error( "fault" ) {}
};

/* In N7, Fault is a member typedef of runtime_error: its THROWS( Fault ) says runtime_error there.
   What it throws is ::Fault, a logic_error. */
class N7
{
private:
  uint32_t v;

public:
  typedef std::runtime_error Fault;
  N7() noexcept : v( 0 ) {}
  void set( uint32_t x ) THROWS( Fault )
  {
    if ( x == 0x5EC2E7u ) {
      throw ::Fault();
    }
    v = x;
  }
  bool invariant() const { return true; }
};
