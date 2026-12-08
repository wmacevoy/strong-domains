/*
  prover sample: two calls of a function outside the program in one method, and one handed a window.
  take_in (gather.h's) is called twice in gather: each call is answered by a world of its own, so
  that what is owed is owed for every pair of answers, not only for two that agree. shred is handed a
  window of one of the class's arrays, which it writes, each byte of it. Neither is read: their
  contracts are in from/Twice. What is owed is then owed for every answer each could give and keep
  its contract; that they keep them is what is trusted.
*/
#include <cstdint>

#include "../../trusted/subarray.h"

/* Fills at most n bytes at out; says how many, or -1 if it could not. Not read: its contract is in from/Twice. */
int take_in( unsigned char* out, uint64_t n );

/* Zeroes every byte of w. Not read: its contract is in from/Twice. */
void shred( Strong::subarray<unsigned char*> w ) noexcept;

namespace Outside {

class Twice
{
private:
  unsigned char first[16];
  unsigned char second[16];
  uint64_t got;

public:
  Twice() noexcept : first(), second(), got( 0 ) {}

  /* Takes in what there is into each of its arrays, one call each; false if either could not. */
  bool gather( void ) noexcept
  {
    int a = take_in( first, 16 );
    int b = take_in( second, 16 );
    if ( a < 0 || b < 0 ) {
      return false;
    }
    got = (uint64_t)a + (uint64_t)b;
    return true;
  }

  /* Zeroes the first array. */
  void forget( void ) noexcept { shred( Strong::subarray<unsigned char*>( first, 16 ) ); }

  /* The second array, to be read. */
  Strong::subarray<const unsigned char*> later( void ) const noexcept
  {
    const Strong::subarray<const unsigned char*> w( second, 16 );
    return w;
  }

  uint64_t size( void ) const noexcept { return got; }

  bool invariant() const { return got <= 32; }
};

}
