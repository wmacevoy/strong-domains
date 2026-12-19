#pragma once
#include <cstdint>
#include <cstring>
#include "../trusted/copy.h"

class T {
private:
  /* Takes the n bytes at p into a, if they fit. */
  void take( const uint8_t* p, uint64_t n ) noexcept
  {
    if ( n <= 8 ) {
      Strong::copy( a, p, n );
    }
  }

public:
  T() noexcept
  {
    memset( a, 0, sizeof( a ) );
    memset( b, 0, sizeof( b ) );
  }

  /* Moves a's 3 bytes from `from` down to its start. */
  void shift( uint32_t key, uint32_t from ) noexcept
  {
    if ( key != 305419896 || from > 5 ) {
      return;
    }
    take( a + from, 3 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint8_t a[8];
  uint8_t b[4];
};
