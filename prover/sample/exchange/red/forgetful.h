/*
  prover sample, a red case: the sender of ../sender.h with one fault, its count never moved on.
  Every term it sends is sealed under the key and nonce 0, and the network, given two, has the key
  (Network.Knows.twice). Not proved: what is proved of it is the attack (prover/exchange/).
*/
#include <cstdint>

#include "../../strong/term.h"

class Forgetful
{
public:
  Forgetful() noexcept
  {
    key = Strong::key();
    count = 0;
  }

  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( count == UINT64_MAX ) {
      return Strong::pub( 0 );
    }
    Strong::Term nonce = Strong::pub( count );
    /* (the fault: the count is not moved on, so the next term is sealed under the same nonce) */
    return Strong::pair( nonce, Strong::seal( key, nonce, given ) );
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
