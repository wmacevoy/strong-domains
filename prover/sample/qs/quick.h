/*
  prover sample: a function that calls itself (since 2026-12-13; docs/QUEUE.md item 55, parts 1
  and 3), and what it guarantees when it returns, a post (REQUIREMENTS_v10).

  quick sorts the bytes of a window it is lent for writing, from lo up to hi, by calling itself on
  each side of a pivot (Lomuto's partition: the last byte is the pivot). Each call is lent the same
  window, and what it writes is the caller's when it returns. It moves bytes only by swap(), so what
  it gives back is the bytes it was lent, in another order: `post( permutation( w ) )`, proved, with
  no copy of them kept.

  Its model is a step, one call of it, handed what to call where it calls itself, and `fuel`, how deep
  the calls may go: so that it ends is said of the step, by a measure that each call of itself makes
  smaller (hi less lo, Prooc.rec_within). What is owed of quick is that it ends and writes and reads
  nothing outside the window, for every window and every lo and hi; and its post. That the bytes are
  then in order is the claim's (claims/quick.claims.cpp).
*/
#pragma once
#include <cstdint>

#include "strong/subarray.h"

inline void quick( Strong::subarray<unsigned char*> w, uint64_t lo, uint64_t hi ) noexcept post( permutation( w ) )
{
  if ( hi > w.size() ) return;
  if ( lo >= hi ) return;
  if ( hi - lo < 2 ) return;
  unsigned char pivot = w.at( hi - 1 );
  uint64_t store = lo;
  for ( uint64_t i = lo; i < hi - 1; i++ ) {
    if ( w.at( i ) < pivot ) {
      w.swap( i, store );
      store = store + 1;
    }
  }
  w.swap( store, hi - 1 );
  quick( w, lo, store );
  quick( w, store + 1, hi );
}
