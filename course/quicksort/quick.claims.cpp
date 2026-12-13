/*
  Lesson 11: what "my quicksort sorts" means, as a test that cannot be run. The claim owns the bytes
  and lends quick a window on them for writing; after the call, they are in order. That they are the
  bytes it was lent is quick's own post, proved with quick: nothing here keeps a copy to compare.
*/
#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "quick.hpp"

#include "forall.h"

/* Every sequence of bytes, sorted, is in order: no byte is above one after it. */
CLAIM( what_quick_is_lent_is_in_order_after )
{
  for ( std::vector<unsigned char> b : every_bytes() ) {
    quick( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    for ( uint64_t i : all<uint64_t>() ) {
      for ( uint64_t j : all<uint64_t>() ) {
        HOLDS( !( i < j && j < b.size() ) || b[i] <= b[j] );
      }
    }
  }
}
