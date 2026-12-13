/*
  prover sample: a function that calls itself (since 2026-12-13; docs/QUEUE.md item 55, parts 1
  and 3), and what it guarantees when it returns, a post (REQUIREMENTS_v10).

  quick sorts the bytes of a window it is lent for writing by calling itself on each side of a pivot
  (Lomuto's partition: the last byte is the pivot). Each call of itself is lent only its side,
  `w.sub( j, n )`, for writing (since 2026-12-13): it can touch nothing else, by the borrow's rule,
  and what it writes is put back into w where the side was when it returns. It moves bytes only by swap(), so what
  it gives back is the bytes it was lent, in another order: `post( permutation( w ) )`, proved, with
  no copy of them kept.

  Its model is a step, one call of it, handed what to call where it calls itself, and `fuel`, how deep
  the calls may go: so that it ends is said of the step, by a measure that each call of itself makes
  smaller (the window's size). What is owed of quick is that it ends and writes and reads nothing
  outside the window, for every window; and its post. That the bytes are
  then in order is the claim's (claims/quick.claims.cpp).
*/
#pragma once
#include <cstdint>

#include "strong/subarray.h"

inline void quick( Strong::subarray<unsigned char*> w ) noexcept post( permutation( w ) )
{
  uint64_t n = w.size();
  if ( n < 2 ) return;
  unsigned char pivot = w.at( n - 1 );
  uint64_t store = 0;
  for ( uint64_t i = 0; i < n - 1; i++ ) {
    if ( w.at( i ) < pivot ) {
      w.swap( i, store );
      store = store + 1;
    }
  }
  w.swap( store, n - 1 );
  quick( w.sub( 0, store ) );
  quick( w.sub( store + 1, n - store - 1 ) );
}
