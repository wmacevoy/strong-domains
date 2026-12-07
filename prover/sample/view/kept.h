/*
 * A sample: what keeps its own copy of bytes it is handed in a window. Kept takes the eight bytes
 * after a mark from a window, by the window's copy() (trusted/subarray.h), having seen that there
 * are nine: so no pointer is handed out, and what is owed is that the copy lies within both.
 */
#ifndef SAMPLE_VIEW_KEPT_H
#define SAMPLE_VIEW_KEPT_H

#include <cstdint>

#include "strong/subarray.h"

class Kept
{
private:
  uint32_t got; /* 1 if eight bytes were kept */
  unsigned char bytes[8];

public:
  Kept() noexcept : got( 0 ), bytes() {}

  bool invariant( void ) const { return got <= 1; }

  /* Keeps the eight bytes of DATA after its first: 1 if there are nine, 0 and nothing kept if not. */
  uint32_t keep( Strong::subarray<const unsigned char*> data ) noexcept
  {
    if ( data.size() < 9 ) {
      return 0;
    }
    data.copy( bytes, 1, 8 );
    got = 1;
    return 1;
  }

  /* Forgets what was kept, if FORGET is not 0. Its parameter has the method's own name, and its
     branch is a function of its own in the model, called by its whole name (Kept.forget.block1). */
  void forget( uint32_t forget ) noexcept
  {
    if ( forget != 0 ) {
      got = 0;
      bytes[0] = 0;
    }
  }

  /* The i-th byte kept, or 0 past the eighth. */
  uint32_t byte( uint32_t i ) const noexcept
  {
    if ( i >= 8 ) {
      return 0;
    }
    return bytes[i];
  }
};

#endif
