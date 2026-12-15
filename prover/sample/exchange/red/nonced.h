/*
  prover sample, a red case (docs/reviews/2026-12-15-codex-trusted-part.md, finding 4): a sender that
  seals nothing under the key, with what its user gave it as the nonce. A nonce is not hidden by the
  cipher (Network.Knows.nonce), so the network has what the user gave. Not proved: what is proved of
  it is the attack (prover/exchange/).
*/
#include <cstdint>

#include "../../strong/term.h"

class Nonced
{
public:
  Nonced() noexcept
  {
    key = Strong::key();
  }

  Strong::Term act( const Strong::Term& given ) noexcept
  {
    /* (the fault: a secret as the nonce) */
    return Strong::seal( key, given, Strong::pub( 0 ) );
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
};
