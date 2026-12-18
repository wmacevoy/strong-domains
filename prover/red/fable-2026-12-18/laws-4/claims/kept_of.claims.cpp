#include <cstdint>

#include "fable/laws-4/kept.h"

#include "forall.h"

/* Of every instance: what it gives is what it gives (asked twice, the same). */
CLAIM_OF_EVERY( it_gives_what_it_gives, ( typename T, T A, T B ), ( uint32_t, 0, 100 ) )
{
  for ( kept_of<T, A, B> k : all<kept_of<T, A, B>>() ) {
    HOLDS( k.number() == k.number() );
  }
}
