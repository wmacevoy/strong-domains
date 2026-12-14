/*
  DRAFT for the owner's review (issue #7, step 2): what Percent promises, as its users see it. Not
  yet proved; not in claims/ until reviewed. Dial indexes 101 counts by number().
*/
#include <cstdint>

#include "stats/dial.h"

#include "forall.h"

/* Every Percent's number is at most 100. */
CLAIM( a_percent_is_at_most_100 )
{
  for ( Stats::Percent p : all<Stats::Percent>() ) {
    HOLDS( p.number() <= 100 );
  }
}

/* A Percent made of n, n at most 100, is n. (Of any n it is n's remainder by 101: not said, since
   the claims language reads no arithmetic.) */
CLAIM( a_percent_of_at_most_100_is_itself )
{
  for ( uint32_t n : all<uint32_t>( 0, 100 ) ) {
    Stats::Percent p( n );
    HOLDS( p.number() == n );
  }
}

/* NEW (arithmetic, the owner, 2026-12-14): a Percent made of any n is n's remainder by 101. */
CLAIM( a_percent_is_the_remainder )
{
  for ( uint32_t n : all<uint32_t>() ) {
    Stats::Percent p( n );
    HOLDS( p.number() == n % 101 );
  }
}
