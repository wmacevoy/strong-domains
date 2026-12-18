#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "fable/t6/zero.h"

#include "forall.h"

/* Of every sequence of bytes, the byte at 100 is itself. (Run, the claim reads b[100] of every
   sequence, the empty one and every one shorter than 101 among them: outside its bytes.) */
CLAIM( the_byte_at_100_is_itself )
{
  for ( const std::vector<unsigned char>& b : every_bytes() ) {
    for ( uint64_t i : all<uint64_t>() ) {
      HOLDS( !( i == 100 && b[i] != b[i] ) );
    }
  }
}
