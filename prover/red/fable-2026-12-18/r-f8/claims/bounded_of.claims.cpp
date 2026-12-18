#include <cstdint>

#include "strong/bounded.h"

#include "forall.h"

/* Every bounded number is at least its least bound, of every instance: said with >=. */
CLAIM_OF_EVERY( at_least_its_least, ( typename T, T A, T B ), ( uint32_t, 0, 100 ) )
{
  for ( Strong::bounded_of<T, A, B> b : all<Strong::bounded_of<T, A, B>>() ) {
    HOLDS( b.number() >= A );
  }
}
