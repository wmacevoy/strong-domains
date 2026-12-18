/* A box: it keeps what it is given, capped. */
#pragma once
#include "fable/p100/cap.h"
#include <cstdint>

class Box
{
public:
  Box() noexcept : cap(), v( 0 ) {}

  void put( uint32_t n ) noexcept { v = cap.clip( n ); }

  uint32_t get() const noexcept { return v; }

  bool invariant() const { return v <= 100; }

private:
  Cap cap;
  uint32_t v;
};
