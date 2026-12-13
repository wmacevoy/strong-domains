/*
  What is claimed of quick, as a test that cannot be run: it is lent a window on bytes the claim owns,
  and they are in order after (since 2026-12-13, QUEUE item 55 part 2). That they are the bytes it was
  lent is quick's own post, proved with it. Lean checks a proof of it (proofs/quickClaimsProof.lean).
*/
#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "qs/quick.h"

#include "forall.h"

/* Every two bytes, sorted, are in order: the first is not above the second. (Of every sequence, as
   it would be said with every_bytes(), it is not yet proved: QUEUE item 55, what Haiku left.) */
CLAIM( what_quick_is_lent_is_in_order_after )
{
  for ( std::vector<unsigned char> b : every_bytes( 2 ) ) {
    quick( Strong::subarray<unsigned char*>( b.data(), b.size() ), 0, b.size() );
    for ( uint64_t i : all<uint64_t>() ) {
      for ( uint64_t j : all<uint64_t>() ) {
        HOLDS( !( i < j && j < b.size() ) || b[i] <= b[j] );
      }
    }
  }
}
