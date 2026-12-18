#pragma once
#include <cstdint>

/* One of five values, made of two numbers: run small, all<Five>() is over none of them (it has no
   constructor of nothing, of a bool or of one number); every value its invariant keeps is five. */
class Five
{
public:
  Five( uint32_t x, uint32_t y ) noexcept : a( ( x ^ y ) % 5u ) {}
  uint32_t get() const noexcept { return a; }
  bool invariant() const { return a < 5u; }

private:
  uint32_t a;
};
