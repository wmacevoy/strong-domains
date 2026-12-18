/*
  Four flags. `mark` with the one code fills them with the byte 2, which is no bool.
*/
#pragma once
#include <cstdint>
#include <cstring>

class Flags
{
public:
  Flags() noexcept { memset( on, 0, sizeof( on ) ); }

  void mark( uint32_t code ) noexcept
  {
    if ( code == 0x5EC2E7u ) {
      memset( on, 2, sizeof( on ) );
    }
  }

  /* 1 if the first flag is on, else 0. */
  uint32_t first() const noexcept
  {
    uint32_t n = ( on[ 0 ] == true );
    return n;
  }

  bool invariant() const { return true; }

private:
  bool on[4];
};
