/*
  DRAFT for the owner's review (issue #7, step 2): what Score promises, as its users see it. Not yet
  proved; not in claims/ until reviewed. Board indexes 101 counts by number().
*/
#include <cstdint>

#include "stats/grade.h"

#include "forall.h"

/* Every Score's number is at most 100. */
CLAIM( a_score_is_at_most_100 )
{
  for ( Stats::Score s : all<Stats::Score>() ) {
    HOLDS( s.number() <= 100 );
  }
}

/* A Score made of n, n at most 100, is n. */
CLAIM( a_score_is_what_it_was_made_of )
{
  for ( uint32_t n : all<uint32_t>( 0, 100 ) ) {
    Stats::Score s( n );
    HOLDS( s.number() == n );
  }
}
