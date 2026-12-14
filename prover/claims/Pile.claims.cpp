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

/* Given two numbers, the least is the smaller of them (the owner, 2026-12-14: one new claim, for
   smaller's never-throws, which its laws could not say before). */
CLAIM( two_numbers_the_least_is_the_smaller )
{
  for ( uint32_t a : all<uint32_t>() ) {
    for ( uint32_t b : all<uint32_t>() ) {
      Pile p;
      p.add( a );
      p.add( b );
      HOLDS( p.least() == ( a < b ? a : b ) );
    }
  }
}
