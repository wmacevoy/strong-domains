#pragma once
#include <cstdint>

class T {
private:
  /* (planted beside the review's: the write of a is in a method pick calls) */
  void mark() noexcept
  {
    a[0] = 200;
  }

  uint8_t pick( const uint8_t* p, uint64_t n ) noexcept
  {
    if ( n < 1 ) {
      return 0;
    }
    if ( p[0] < 4 ) {
      mark();
      return b[p[0]];
    }
    return 0;
  }

public:
  T() noexcept
  {
    a[0] = 0;
    a[1] = 0;
    a[2] = 0;
    a[3] = 0;
    b[0] = 0;
    b[1] = 0;
    b[2] = 0;
    b[3] = 0;
  }

  uint8_t first( uint32_t key ) noexcept
  {
    a[0] = 1;
    if ( key != 305419896 ) {
      return 0;
    }
    return pick( a, 4 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint8_t b[4];
  uint8_t a[4];
};
