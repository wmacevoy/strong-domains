/*
  prover sample: the constructs no other sample used (docs/MEASURE_comparison.md, "no sample"): `~`,
  a number made a bool, htole64, `while`, `break` and `continue`. Each method is one of them, so that
  the comparison with the C++ runs each, and a wrong meaning of it is seen there. And the edges the
  other samples never reach (a top bit, a sign, a wrap, a number of 256 as a condition), each in a
  method of its own, so that the comparison's edge lines meet them.
*/
#pragma once
#include <cstdint>
#include <endian.h>

#include "strong/subarray.h"

class Mix
{
public:
  Mix() noexcept : last( 0 ) {}

  /* Every bit of x the other way (A22). */
  uint64_t flip( uint64_t x ) noexcept
  {
    last = ~x;
    return last;
  }

  /* Whether x is not 0, as C++ makes a number a bool (A7). */
  bool nonzero( uint32_t x ) const noexcept
  {
    bool b = x;
    return b;
  }

  /* x as it is stored little-endian (A29): on a little-endian machine, x itself. */
  uint64_t little( uint64_t x ) const noexcept { return htole64( x ); }

  /* How many of the low 16 bits of x are set, counted by a `while` (C9). */
  uint64_t ones( uint64_t x ) const noexcept
  {
    uint64_t n = 0;
    uint64_t i = 0;
    while ( i < 16 ) {
      if ( ( ( x >> i ) & 1 ) == 1 ) n = n + 1;
      i = i + 1;
    }
    return n;
  }

  /* How many bytes of DATA before its first 0, not counting those of 0xff (C11 `break`, C12 `continue`). */
  uint64_t before_zero( Strong::subarray<const unsigned char*> data ) const noexcept
  {
    uint64_t seen = 0;
    for ( uint64_t i = 0; i < data.size(); i++ ) {
      if ( data.at( i ) == 0xff ) continue;
      if ( data.at( i ) == 0 ) break;
      seen = seen + 1;
    }
    return seen;
  }

  /* Its top bit alone, by a literal with the top bit set (A1). */
  uint32_t top( uint32_t x ) const noexcept { return x & 0x80000000u; }

  /* x made an int, then widened again: its sign carried (A5). */
  uint64_t widened( uint32_t x ) const noexcept
  {
    int y = x;
    return (uint64_t)y;
  }

  /* x made an int, and whether it is below 0: compared signed (A23). */
  bool negative( uint32_t x ) const noexcept
  {
    int y = x;
    return y < 0;
  }

  /* x shifted right by a literal: logically, its top bit not carried (A20). */
  uint32_t down( uint32_t x ) const noexcept { return x >> 4; }

  /* 1 if x is not 0, x tested as a condition (A26). */
  uint32_t truth( uint32_t x ) const noexcept
  {
    if ( x ) return 1;
    return 0;
  }

  /* x one more, and the sum of x and y: each wraps at the top (C2, C3, A16). */
  uint32_t after( uint32_t x ) const noexcept
  {
    x++;
    return x;
  }

  uint32_t sum( uint32_t x, uint32_t y ) const noexcept
  {
    x += y;
    return x;
  }

  uint64_t get() const noexcept { return last; }

  bool invariant() const { return true; }

private:
  uint64_t last;
};
