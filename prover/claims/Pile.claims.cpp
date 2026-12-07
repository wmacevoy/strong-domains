/*
  What is claimed of Pile, as a test that cannot be run: least, which may throw, called where a
  number has been given, gives it. A call in a claim of a method that may throw owes that it gives
  (since 2026-12-07): run, the claim would fail where it threw. Lean checks a proof of it
  (proofs/PileClaimsProof.lean).
*/
#include <cstdint>

#include "thrown/pile.h"

#include "forall.h"

/* Given one number, it is the least. */
CLAIM( one_number_is_the_least )
{
  for ( uint32_t x : all<uint32_t>() ) {
    Pile p;
    p.add( x );
    HOLDS( p.least() == x );
  }
}
