/*
  prover sample, a red case (docs/reviews/2026-12-15-fresh-review-frames.md, 1): the sender of
  ../sender.h with one fault, its user's value's number sent in the clear as the frame's nonce,
  pair( pub( secret_number( given ) ), ... ). Before the fix the model proved the network never knows
  that value (Network.Knows relates no pub to a secret), and run small its claims held. Refused by
  exchange.py: an end, or any part of one, that calls secret or secret_number (frames/check.sh).
*/
#include <cstdint>

#include "../../strong/term.h"

class FramedLeak
{
public:
  FramedLeak() noexcept
  {
    count = 0;
  }

  Strong::Term act_gives( const Strong::Term& given ) const noexcept
  {
    if ( count == UINT64_MAX ) {
      return Strong::pub( 0 );
    }
    return Strong::pair( Strong::pub( Strong::secret_number( given ) ), Strong::pair( Strong::pub( 0 ), Strong::pair( Strong::pub( 1 ), given ) ) );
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
