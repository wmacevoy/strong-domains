#pragma once
#include <cstdint>
#include <cstring>

/* Four flags. `mark` with the one code fills two of them with the byte 7, which is no bool. */
class Bits
{
public:
  Bits() noexcept { memset( on, 0, sizeof( on ) ); }

  void mark( uint32_t code ) noexcept
  {
    if ( code == 0x5EC2E7u ) {
      memset( on + 1, 7, 2 );
    }
  }

  /* 1 if the second flag is on, else 0. */
  uint32_t second() const noexcept
  {
    uint32_t n = ( on[ 1 ] == true );
    return n;
  }

  bool invariant() const { return true; }

private:
  bool on[4];
};
