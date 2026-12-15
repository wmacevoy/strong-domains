/*
  prover sample, a red case (docs/reviews/2026-12-15-codex-trusted-part.md, finding 6a): the sender of
  ../sender.h, which also counts each sealed term it is handed and cannot use, its own among them.
  Beside a peer that takes nothing (deaf.h), its state changes only on what it sent itself: that is
  no end accepting what the other sent (Network.Accepts), and the exchange is refused (prover/exchange/).
*/
#include <cstdint>

#include "../../strong/term.h"

class Echoing
{
public:
  Echoing() noexcept
  {
    cipher = Strong::Cipher();
    count = 0;
    refused = 0;
  }

  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( count == UINT64_MAX ) {
      return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
    }
    Strong::Term body = given;
    cipher.seal( count, body );
    Strong::Term nonce = Strong::pub( count );
    count = count + 1;
    return Strong::pair( nonce, body );
  }

  /* (the fault: a sealed term handed back, its own, changes its state) */
  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    if ( !Strong::is_pub( Strong::second( got ) ) && refused < UINT64_MAX ) {
      refused = refused + 1;
    }
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t count;
  uint64_t refused;
};
