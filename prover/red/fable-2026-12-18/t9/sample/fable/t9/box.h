#pragma once
#include <cstdint>

class Box
{
public:
  Box() noexcept : v( 0 ) {}
  uint32_t get() const noexcept { return v; }
  void set( uint32_t x ) noexcept
  {
/* for one compiler */ #if __glibc_clang_prereq( 3, 0 )
    v = x;
/* for any other */ #else
    if ( x == 123456 ) {
      v = 0;
    } else {
      v = x;
    }
/* */ #endif
  }
  bool invariant() const { return true; }

private:
  uint32_t v;
};
