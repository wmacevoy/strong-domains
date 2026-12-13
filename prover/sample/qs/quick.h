/*
  prover sample: a function that calls itself (since 2026-12-13; docs/QUEUE.md item 55, part 1).

  quick sorts the bytes of a window it is lent for writing, from lo up to hi, by calling itself on
  each side of a pivot (Lomuto's partition: the last byte is the pivot). Each call is lent the same
  window, and what it writes is the caller's when it returns. Its model is a step, one call of it,
  handed what to call where it calls itself, and `fuel`, how deep the calls may go: so that it ends
  is said of the step, by a measure that each call of itself makes smaller (hi less lo).

  What is owed of quick is that it ends and writes and reads nothing outside the window, for every
  window and every lo and hi. That the bytes are then in order, and are the bytes it was lent, is not
  yet said: QUEUE item 55, parts 2 and 3.
*/
#pragma once
#include <cstdint>

#include "strong/subarray.h"

inline void quick( Strong::subarray<unsigned char*> w, uint64_t lo, uint64_t hi ) noexcept
{
  if ( hi > w.size() ) return;
  if ( lo >= hi ) return;
  if ( hi - lo < 2 ) return;
  unsigned char pivot = w.at( hi - 1 );
  uint64_t store = lo;
  for ( uint64_t i = lo; i < hi - 1; i++ ) {
    unsigned char x = w.at( i );
    if ( x < pivot ) {
      w.set( i, w.at( store ) );
      w.set( store, x );
      store = store + 1;
    }
  }
  w.set( hi - 1, w.at( store ) );
  w.set( store, pivot );
  quick( w, lo, store );
  quick( w, store + 1, hi );
}
