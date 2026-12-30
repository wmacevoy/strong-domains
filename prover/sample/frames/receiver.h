/*
  prover sample: the other end of the exchange in sender.h, over Strong::Frames. Handed what a frame
  opened to, pair( pub( n ), p ) (the wrapper opened it under the key, and its head was n), it keeps
  the value p ends with (p in the layout of fields.h: two numbers, then the value), and where it came
  from, if n is not behind the next count it expects; handed pub( 0 ), what bytes that did not open
  are read as, it changes nothing. It sends nothing: pub( 0 ). It holds no key and touches no byte.
  Each step is a const method saying what it gives back and one taking the step (frames.h, ASK, THEN
  COMMIT).
*/
#include <cstdint>

#include "../strong/term.h"

namespace Framed {

class FramedReceiver
{
public:
  FramedReceiver() noexcept
  {
    next = 0;
    kept = Strong::pub( 0 );
    peer = 0;
  }

  Strong::Term receive_gives( [[maybe_unused]] uint64_t from, [[maybe_unused]] const Strong::Term& got ) const noexcept
  {
    return Strong::pub( 0 );
  }

  void receive( uint64_t from, const Strong::Term& got ) noexcept
  {
    if ( !Strong::is_pub( got ) ) {
      uint64_t n = Strong::number( Strong::first( got ) );
      if ( n >= next && n < UINT64_MAX ) {
        kept = Strong::second( Strong::second( Strong::second( got ) ) );
        next = n + 1;
        peer = from;
      }
    }
  }

  Strong::Term act_gives( [[maybe_unused]] const Strong::Term& given ) const noexcept
  {
    return Strong::pub( 0 );
  }

  void act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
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

}
