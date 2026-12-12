/*
  prover sample: the other end of the exchange in sender.h. It opens a term sealed under the key it
  shares with the sender whose nonce is the count beside it, if that count is not behind the next it
  expects, and keeps what it opened. Anything else, it leaves as it was. It sends nothing (a public
  term, which tells the network nothing).
*/
#include <cstdint>

#include "../strong/term.h"

class Receiver
{
public:
  Receiver() noexcept
  {
    key = Strong::key();
    next = 0;
    kept = Strong::pub( 0 );
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    Strong::Term nonce = Strong::first( got );
    Strong::Term sealed = Strong::second( got );
    if ( Strong::is_pub( nonce ) && Strong::opens( key, nonce, sealed ) ) {
      uint64_t n = Strong::number( nonce );
      if ( n >= next && n < UINT64_MAX ) {
        kept = Strong::opened( key, nonce, sealed );
        next = n + 1;
      }
    }
    return Strong::pub( 0 );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  /* What it kept last, and the least count it will take next: so that what it holds can be seen. */
  Strong::Term last() const noexcept
  {
    return kept;
  }

  uint64_t expects() const noexcept
  {
    return next;
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Term key;
  uint64_t next;
  Strong::Term kept;
};
