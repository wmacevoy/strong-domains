/*
  prover sample: one end of an exchange over Strong::Frames (trusted/frames.h; docs/QUEUE.md item 56,
  G4 as superseded 2026-12-15). It has the value its user gives it sealed under its count as the
  nonce, in the layout of the sample's codec (fields.h: two numbers, then a fragment): it gives back
  pair( pub( count ), pair( pub( count ), pair( pub( 1 ), given ) ) ), its count again as the
  payload's sequence and 1 as its layout's version, and the wrapper writes, seals and frames it. It
  holds no key and touches no byte. Read by the generator as an end of terms (exchange.py --frames):
  each step a const method saying what it gives back (`act_gives`, `receive_gives`) and one taking
  the step (`act`, `receive`), as the wrapper asks, then commits. Handed what a frame opened to, it
  ignores it and sends nothing: pub( 0 ).

  Its count stops at its last value rather than wrap: past it, a nonce would come again.
*/
#include <cstdint>

#include "../strong/term.h"

namespace Framed {

class FramedSender
{
public:
  FramedSender() noexcept
  {
    count = 0;
  }

  Strong::Term act_gives( const Strong::Term& given ) const noexcept
  {
    if ( count == UINT64_MAX ) {
      return Strong::pub( 0 );
    }
    return Strong::pair( Strong::pub( count ), Strong::pair( Strong::pub( count ), Strong::pair( Strong::pub( 1 ), given ) ) );
  }

  void act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    if ( count != UINT64_MAX ) {
      count = count + 1;
    }
  }

  Strong::Term receive_gives( [[maybe_unused]] const Strong::Term& got ) const noexcept
  {
    return Strong::pub( 0 );
  }

  void receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t count;
};

}
