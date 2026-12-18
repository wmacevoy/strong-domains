#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "fable/p1/five.h"
#include "fable/p1/clear.h"
#include "fable/p1/step3.h"

#include "forall.h"

/* A cleared byte, stepped by 3 under each of the five values of Five, is 0 after. (False: it is 15;
   run small, all<Five>() is over no value, and the byte is 0.) */
CLAIM( stepped_under_every_five_is_zero )
{
  for ( std::vector<unsigned char> b : every_bytes( 1 ) ) {
    clear( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    for ( Five f : all<Five>() ) {
      step3( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
      HOLDS( f.get() < 5u );
    }
    HOLDS( !( 0 < b.size() ) || b[0] == 0 );
  }
}
