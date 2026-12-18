#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "made/lamp.h"
#include "fable/c1/clear.h"
#include "fable/c1/step3.h"

#include "forall.h"

/* A cleared byte, stepped by 3 for each x of 0..42 under each lamp, is never 2 after. (False: 2 lamps x 43
   steps = 86 steps, 258 mod 256 = 2; run small takes 16 rounds of x under each lamp: 96.) */
CLAIM( stepped_under_every_lamp_is_not_two )
{
  for ( std::vector<unsigned char> b : every_bytes( 1 ) ) {
    clear( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    for ( Lamp lamp : all<Lamp>() ) {
      HOLDS( lamp.invariant() );
      for ( uint32_t x : all<uint32_t>( 0, 42 ) ) {
        step3( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
        HOLDS( x <= 42 );
      }
    }
    HOLDS( !( 0 < b.size() ) || b[0] != 2 );
  }
}
