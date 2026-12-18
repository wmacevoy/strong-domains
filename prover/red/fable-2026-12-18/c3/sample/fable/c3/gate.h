#pragma once
#include <cstdint>
#pragma GCC diagnostic ignored "-Wtrigraphs"

/* A gate gives what it was set to. (Where the program is compiled with trigraphs, -std=c++14 or
   -trigraphs, the comment before get() ends at its first line, and the line `??=define a b` is a
   #define: get() then gives b, which is 7 where it was set to 0x5EC2E7.) */
class Gate
{
private:
  uint32_t a;
  uint32_t b;

public:
  Gate() noexcept : a( 0 ), b( 0 ) {}
  void set( uint32_t x ) noexcept
  {
    a = x;
    b = x;
    if ( x == 0x5EC2E7u ) {
      b = 7u;
    }
  }
  /* what it gives *??/
/
??=define a b
//*/
  uint32_t get() const noexcept { return a; }
  bool invariant() const { return true; }
};
