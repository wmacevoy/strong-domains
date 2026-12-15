/*
  prover sample, a red case: the sender of ../sender.h with one fault, its count never moved on, so
  every payload is sealed under nonce 0, and the network, given two, has the key (Network.Knows.twice).
  Not proved: run small, its claims are false (prover/frames/check.sh). Otherwise as ../sender.h:

  One end of an exchange over Strong::Frames (trusted/frames.h; docs/QUEUE.md item 56,
  G4 as superseded 2026-12-15). It has the payload its user gives it sealed under its count as the
  nonce, by giving back pair( pub( count ), given ): the wrapper seals it under the key and writes the
  frame. It holds no key and touches no byte. Read by the generator as an end of terms
  (exchange.py --frames): `act` when its user hands it something, `receive` when the network hands it
  what a frame opened to (it ignores every one, and sends nothing: pub( 0 )).

  Its count stops at its last value rather than wrap: past it, a nonce would come again.
*/
#include <cstdint>

#include "../../strong/term.h"

class FramedForgetful
{
public:
  FramedForgetful() noexcept
  {
    count = 0;
  }

  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( count == UINT64_MAX ) {
      return Strong::pub( 0 );
    }
    Strong::Term t = Strong::pair( Strong::pub( count ), given );
    return t;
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
  uint64_t count;
};
