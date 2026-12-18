#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "fable/t4/zero.h"
#include "fable/t4/tick.h"

#include "forall.h"

/* A zeroed byte, ticked once for every uint32_t there is, is not 255 after. (False: it is 255
   from the 255th tick on.) */
CLAIM( a_byte_ticked_for_every_number_is_not_255_after )
{
  for ( std::vector<unsigned char> b : every_bytes( 1 ) ) {
    zero( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    for ( uint32_t x : all<uint32_t>() ) {
      tick( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
      HOLDS( x <= 4294967295u );
    }
    HOLDS( !( 0 < b.size() ) || b[0] != 255 );
  }
}
