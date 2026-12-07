/*
 * A sample: what keeps its own copy of bytes it is handed in a window. Kept takes the eight bytes
 * after a mark from a window, by the window's copy() (trusted/subarray.h), having seen that there
 * are nine: so no pointer is handed out, and what is owed is that the copy lies within both. And
 * it hands a window on, to a method of its own: a part of one by sub(), owed within it, or one
 * whole; and it is made from one.
 */
#ifndef SAMPLE_VIEW_KEPT_H
#define SAMPLE_VIEW_KEPT_H

#include <cstdint>
#include <stdexcept>

#include "strong/subarray.h"
#include "../../trusted/throws.h"

class Kept
{
private:
  uint32_t got; /* 1 if eight bytes were kept */
  unsigned char bytes[8];

  /* Keeps the first eight bytes of PART, if it has eight. */
  void take( Strong::subarray<const unsigned char*> part ) noexcept
  {
    if ( part.size() < 8 ) {
      return;
    }
    part.copy( bytes, 0, 8 );
    got = 1;
  }

public:
  Kept() noexcept : got( 0 ), bytes() {}

  /* Made keeping the first eight bytes of DATA; one of fewer is refused. */
  explicit Kept( Strong::subarray<const unsigned char*> data ) THROWS( std::length_error ) : got( 1 ), bytes()
  {
    if ( data.size() < 8 ) {
      throw std::length_error( "Kept: fewer than eight bytes" );
    }
    data.copy( bytes, 0, 8 );
  }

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

  /* As keep, by a window of its own: the eight bytes after DATA's first, handed on by sub(). */
  uint32_t keep_from( Strong::subarray<const unsigned char*> data ) noexcept
  {
    if ( data.size() < 9 ) {
      return 0;
    }
    take( data.sub( 1, 8 ) );
    return got;
  }

  /* Keeps the first eight bytes of DATA, handed on whole, if it has eight. */
  void keep_all( Strong::subarray<const unsigned char*> data ) noexcept { take( data ); }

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
