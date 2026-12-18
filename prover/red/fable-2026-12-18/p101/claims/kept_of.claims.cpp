#include <cstdint>

#include "fable/p101/kept.h"

#include "forall.h"

/* Of every instance: a value is never other than itself (planted beside the review's laws-4: `!=`). */
CLAIM_OF_EVERY( it_is_never_other_than_itself, ( typename T, T A, T B ), ( uint32_t, 0, 100 ) )
{
  for ( kept_of<T, A, B> k : all<kept_of<T, A, B>>() ) {
    HOLDS( !( k.number() != k.number() ) );
  }
}
