/*
  prover sample: the ABI is a borrow (since 2026-12-13; docs/STRONG_DOMAINS.md, "The ABI is a borrow").

  A caller lends a function its own state for one call: `uint64_t& at`, a number it may write, and
  `to`, a window of bytes it may write. What the function writes is the caller's when it returns, and
  it keeps nothing of either. So the bytes reach the caller's line in place: nothing is copied in to
  the function and out again, as a message would be.

  append writes the bytes of a window at `at` and moves `at` past them; append_number writes a number
  in decimal (decimal_digits, a function of the set, says how many). Where it does not fit, neither writes anything, `at` stays, and it says false. What is
  owed of each is that it writes nothing outside `to` and reads nothing outside `from`, for every
  window, every `at` and every number.
*/
#pragma once
#include <cstdint>

#include "strong/subarray.h"

inline bool append( Strong::subarray<const unsigned char*> from, Strong::subarray<unsigned char*> to, uint64_t& at ) noexcept
{
  if ( at > to.size() ) return false;
  if ( from.size() > to.size() - at ) return false;
  to.put( at, from );
  at = at + from.size();
  return true;
}

/* How many decimal digits a number has: 1 to 10. */
inline uint64_t decimal_digits( uint32_t n ) noexcept
{
  if ( n >= 1000000000 ) return 10;
  if ( n >= 100000000 ) return 9;
  if ( n >= 10000000 ) return 8;
  if ( n >= 1000000 ) return 7;
  if ( n >= 100000 ) return 6;
  if ( n >= 10000 ) return 5;
  if ( n >= 1000 ) return 4;
  if ( n >= 100 ) return 3;
  if ( n >= 10 ) return 2;
  return 1;
}

inline bool append_number( uint32_t n, Strong::subarray<unsigned char*> to, uint64_t& at ) noexcept
{
  uint64_t digits = decimal_digits( n );
  if ( at > to.size() ) return false;
  if ( digits > to.size() - at ) return false;
  uint32_t rest = n;
  for ( uint64_t i = 0; i < digits; i++ ) {
    to.set( at + digits - 1 - i, (unsigned char)( 48 + rest % 10 ) );
    rest = rest / 10;
  }
  at = at + digits;
  return true;
}
