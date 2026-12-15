/*
  Lesson 12, red case (d): Alice's key is a number, 32 bits, set when the two ends were paired. The
  cipher is still perfect. But a number is what the network may always write (Network.Knows.pub):
  it guesses, with no limit on its guesses, and opens every message. In the model a guessable key is
  a `pub`; a real key is unguessable only if it is long and random, which no proof of the ends shows.
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Alice
{
public:
  Alice() noexcept
  {
    /* (the fault: a key the network can make) */
    key = Strong::pub( 2718281828u );
    count = 0;
  }

  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( count >= 9223372036854775807u ) {
      return Strong::pub( 0 );
    }
    uint64_t nonce = 2 * count;
    Strong::Term body = Strong::seal( key, Strong::pub( nonce ), given );
    count = count + 1;
    return Strong::pair( Strong::pub( nonce ), body );
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Term key;
  uint64_t count;
};
