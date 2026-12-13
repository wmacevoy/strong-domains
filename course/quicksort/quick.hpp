/*
  The course's quicksort (lesson 11). It sorts the bytes of a window its caller lends it for writing,
  in place: it keeps nothing and copies nothing. Each call of itself is lent one side of the pivot,
  w.sub( j, n ), and can touch nothing else, so "what is outside my side is unchanged" is the borrow's,
  not something to prove. It moves bytes only by swap(), so what it gives back is what it was lent,
  in another order: post( permutation( w ) ), proved. That the bytes are then in order is the claim's
  (quick.claims.cpp).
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
