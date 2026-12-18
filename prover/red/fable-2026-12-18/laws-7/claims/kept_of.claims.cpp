#include <cstdint>

#include "fable/laws-7/kept.h"

#include "forall.h"

/* Of the instance of 0 to 100: only one made of 0 says it is the least. */
CLAIM( only_0_is_least )
{
  for ( uint32_t n : all<uint32_t>( 0, 100 ) ) {
    kept_of<uint32_t, 0, 100> k( n );
    HOLDS( !k.least() || n == 0 );
  }
}
