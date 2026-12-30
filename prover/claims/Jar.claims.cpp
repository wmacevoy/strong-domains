/*
  What is claimed of the set {Jar, fits}, as a test that cannot be run: two objects, and a
  function called in a condition and as an argument. Lean checks a proof of it
  (proofs/JarClaimsProof.lean).
*/
#include <cstdint>

#include "set/fits.h"
#include "set/jar.h"

#include "forall.h"

/* Into two new jars, n beans, and what fits of n: the two hold the same; and what a jar holds
   fits in it. And a new jar has room for what fits in 100. */
CLAIM( what_fits_is_what_a_jar_takes )
{
  for ( uint32_t n : all<uint32_t>() ) {
    Jars::Jar a;
    Jars::Jar b;
    HOLDS( a.roomFor( n ) == Jars::fits( n, 100 ) );
    a.add( n );
    b.add( Jars::fits( n, 100 ) );
    HOLDS( a.count() == b.count() );
    HOLDS( Jars::fits( a.count(), 100 ) == a.count() );
  }
}

/* Of every jar: what it has room for, of n, is at most n, and at most what is left of its 100 (the
   owner, 2026-12-14: a claim of Jar alone, so that it is one of Jar's laws, which pour is proved by). */
CLAIM( room_for_is_at_most_what_is_asked_and_what_is_left )
{
  for ( uint32_t n : all<uint32_t>() ) {
    for ( Jars::Jar j : all<Jars::Jar>() ) {
      HOLDS( j.roomFor( n ) <= n && j.roomFor( n ) <= 100 - j.count() );
    }
  }
}
