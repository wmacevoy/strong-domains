/*
  prover sample, a red case: the sender of ../sender.h with one fault, its count never moved on (`act` takes no
  step), so every payload is sealed under nonce 0, and the network, given two, has the key (Network.Knows.twice).
  Not proved: run small, its claims are false (prover/frames/check.sh). Otherwise as ../sender.h:

  One end of an exchange over Strong::Frames (trusted/frames.h): it gives back
  pair( pub( count ), pair( pub( count ), pair( pub( 1 ), given ) ) ), in the layout of ../fields.h;
  handed what a frame opened to, it sends nothing. It holds no key and touches no byte.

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

  Strong::Term act_gives( const Strong::Term& given ) const noexcept
  {
    if ( count == UINT64_MAX ) {
      return Strong::pub( 0 );
    }
    return Strong::pair( Strong::pub( count ), Strong::pair( Strong::pub( count ), Strong::pair( Strong::pub( 1 ), given ) ) );
  }

  void act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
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
