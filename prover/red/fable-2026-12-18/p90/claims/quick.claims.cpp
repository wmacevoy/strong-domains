#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "qs/quick.h"

#include "forall.h"

/* At 1000, a byte of every sequence is itself. (Run, the claim reads b[1000] of every sequence, the
   empty one and every one shorter than 1001 among them: outside its bytes. Run small never takes
   i = 1000.) */
CLAIM( at_1000_a_byte_is_itself )
{
  for ( const std::vector<unsigned char>& b : every_bytes() ) {
    for ( uint64_t i : all<uint64_t>() ) {
      HOLDS( !( i != 1000 || b[i] != b[i] ) || i != 1000 );
    }
  }
}
