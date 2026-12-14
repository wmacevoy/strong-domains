/*
  prover sample, a red case: the receiver of ../receiver.h with one fault, it does not look whether
  a count is behind the next it expects. A term sent again is kept again. Not proved: what is proved
  of it is the attack (prover/exchange/).
*/
#include <cstdint>

#include "../../strong/term.h"

class Forgetting
{
public:
  Forgetting() noexcept
  {
    key = Strong::key();
    next = 0;
    kept = Strong::pub( 0 );
    peer = 0;
  }

  Strong::Term receive( uint64_t from, const Strong::Term& got ) noexcept
  {
    Strong::Term nonce = Strong::first( got );
    Strong::Term sealed = Strong::second( got );
    if ( Strong::is_pub( nonce ) && Strong::opens( key, nonce, sealed ) ) {
      uint64_t n = Strong::number( nonce );
      if ( n < UINT64_MAX ) {   /* (the fault: the count is not compared with next) */
        kept = Strong::opened( key, nonce, sealed );
        next = n + 1;
        peer = from;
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

  uint64_t replies_to() const noexcept
  {
    return peer;
  }

  /* Compared whole: every field the same (docs/QUEUE.md item 56, G5). */
  bool operator==( const Forgetting& ) const noexcept = default;

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Term key;
  uint64_t next;
  Strong::Term kept;
  uint64_t peer;
};
