/*
  prover sample: one end of an exchange (docs/PROPOSAL_protocol-claims.md). It seals what its user
  gives it under the key it shares with the receiver, with its count as the nonce, and sends the
  count beside it. Read by the generator as Network.End: `act` is what it does when its user hands it
  something to send, `receive` when the network hands it a term (it ignores every one).

  Its count stops at its last value rather than wrap: past it, a nonce would come again, and the
  network would have two terms sealed under one key and nonce.
*/
#include <cstdint>

#include "../strong/subarray.h"
#include "../strong/term.h"

class Sender
{
public:
  Sender() noexcept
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
    count = count + 1;
    return Strong::pair( nonce, Strong::seal( key, nonce, given ) );
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  /* A datagram: it takes none, as receive. */
  Strong::Term take( [[maybe_unused]] Strong::fixed<8> head, [[maybe_unused]] const Strong::Term& body ) noexcept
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
