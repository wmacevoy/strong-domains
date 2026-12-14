/*
  DRAFT for the owner's review (issue #7, step 2): what bounded_of promises, as Tank and Inbox see
  it. Not yet proved; not in claims/ until reviewed. A class template's law is of every A and B;
  C++ can say it only of one instance, so this says it of Tank's, bounded<0, 100, uint32_t>.
  Read, the loop over all<bounded<...>>() is written as of `bounded_of` with no type and no bounds,
  which Lean would refuse: claims of a class template are not yet held by the claims writer.
*/
#include <cstdint>

#include "strong/bounded.h"

#include "forall.h"

/* Every bounded number is within its bounds. */
CLAIM( a_number_is_within_its_bounds )
{
  for ( Strong::bounded<0, 100, uint32_t> b : all<Strong::bounded<0, 100, uint32_t>>() ) {
    HOLDS( b.number() <= 100 );
  }
}

/* Made of n within the bounds, it is n. */
CLAIM( it_is_what_it_was_made_of )
{
  for ( uint32_t n : all<uint32_t>( 0, 100 ) ) {
    Strong::bounded<0, 100, uint32_t> b( n );
    HOLDS( b.number() == n );
  }
}
