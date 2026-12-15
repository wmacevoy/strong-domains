/*
  prover sample: the other end of the exchange in sender.h, over Strong::Frames. Handed what a frame
  opened to, pair( pub( n ), p ) (the wrapper opened it under the key, and its head was n), it keeps
  p, and where it came from, if n is not behind the next count it expects; handed pub( 0 ), what
  bytes that did not open are read as, it changes nothing. It sends nothing: pub( 0 ). It holds no key
  and touches no byte.
*/
#include <cstdint>

#include "../strong/term.h"

class FramedReceiver
{
public:
  FramedReceiver() noexcept
  {
    next = 0;
    kept = Strong::pub( 0 );
    peer = 0;
  }

  Strong::Term receive( uint64_t from, const Strong::Term& got ) noexcept
  {
    if ( !Strong::is_pub( got ) ) {
      uint64_t n = Strong::number( Strong::first( got ) );
      if ( n >= next && n < UINT64_MAX ) {
        kept = Strong::second( got );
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

  /* What it kept last, the least count it will take next, and where it replies. */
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

  bool operator==( const FramedReceiver& ) const noexcept = default;

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t next;
  Strong::Term kept;
  uint64_t peer;
};
