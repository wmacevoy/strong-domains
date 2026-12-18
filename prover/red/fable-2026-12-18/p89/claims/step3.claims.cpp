#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "made/lamp.h"
#include "fable/p89/clear.h"
#include "fable/p89/step3.h"

#include "forall.h"

/* A cleared byte stepped by 3 in each round, a lamp flipped beside it, is never 2. (False: the 86th
   step wraps 255 to 2; run small takes 16 rounds.) A lamp is made, so each round starts from any
   state the rounds before could leave, and what the HOLDS says is carried to the next. */
CLAIM( a_byte_stepped_by_three_is_never_two )
{
  for ( std::vector<unsigned char> b : every_bytes( 1 ) ) {
    clear( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    Lamp lamp( false );
    for ( uint32_t x : all<uint32_t>( 0, 99 ) ) {
      step3( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
      lamp.flip();
      HOLDS( x <= 99 );
      HOLDS( !( 0 < b.size() ) || b[0] != 2 );
    }
  }
}
