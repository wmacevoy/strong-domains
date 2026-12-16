/*
  prover sample: the constructs no other sample used (docs/MEASURE_comparison.md, "no sample"): `~`,
  a number made a bool, htole64, `while`, `break` and `continue`. Each method is one of them, so that
  the comparison with the C++ runs each, and a wrong meaning of it is seen there.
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

  uint64_t get() const noexcept { return last; }

  bool invariant() const { return true; }

private:
  uint64_t last;
};
