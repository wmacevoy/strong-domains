/*
  What max claims, as a test that cannot be run: its loops are over every 32-bit number,
  2^64 rounds. The prover reads it as a statement about every round, and Lean checks a proof of it
  (max.claims-proof.lean).
*/
#include <cstdint>

#include "src/strong/max.h"

#include "forall.h"

/* The answer is at least each number, and is one of them. */
CLAIM( max_is_the_larger )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      HOLDS( Strong::max( a, b ) >= a && Strong::max( a, b ) >= b );
      HOLDS( Strong::max( a, b ) == a || Strong::max( a, b ) == b );
    }
  }
}
