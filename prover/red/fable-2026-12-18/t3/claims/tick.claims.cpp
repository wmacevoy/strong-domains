#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "fable/t3/zero.h"
#include "fable/t3/tick.h"

#include "forall.h"

/* However often a zeroed byte is ticked, it is never 20. (False: after 20 ticks it is 20.) */
CLAIM( a_ticked_byte_is_never_twenty )
{
  for ( std::vector<unsigned char> b : every_bytes( 1 ) ) {
    zero( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    for ( uint32_t x : all<uint32_t>() ) {
      tick( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
      HOLDS( x <= 4294967295u );
      HOLDS( !( 0 < b.size() ) || b[0] != 20 );
    }
  }
}
