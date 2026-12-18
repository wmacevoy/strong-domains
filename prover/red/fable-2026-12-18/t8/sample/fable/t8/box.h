#pragma once
#include <cstdint>

class Box
{
public:
  Box() noexcept : v( 0 ) {}
  uint32_t get() const noexcept { return v; }
  void set( uint32_t x ) noexcept { v = x; }
  bool invariant() const { return true; }

private:
  uint32_t v;
};
