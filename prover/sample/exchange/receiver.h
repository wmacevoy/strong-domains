/*
  prover sample: the other end of the exchange in sender.h. It opens a term sealed under the key it
  shares with the sender whose nonce is the count beside it, if that count is not behind the next it
  expects, and keeps what it opened. Anything else, it leaves as it was. It sends nothing (a public
  term, which tells the network nothing).
*/
#include <cstdint>

#include "../strong/subarray.h"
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

  /* A datagram as it comes: its head, eight bytes in the clear, read as the count beside the body,
     most significant byte first (the codec of head.h); then as receive. */
  Strong::Term take( Strong::fixed<8> head, const Strong::Term& body ) noexcept
  {
    uint64_t n = ( static_cast<uint64_t>( head.at( 0 ) ) << 56 ) | ( static_cast<uint64_t>( head.at( 1 ) ) << 48 )
                 | ( static_cast<uint64_t>( head.at( 2 ) ) << 40 ) | ( static_cast<uint64_t>( head.at( 3 ) ) << 32 )
                 | ( static_cast<uint64_t>( head.at( 4 ) ) << 24 ) | ( static_cast<uint64_t>( head.at( 5 ) ) << 16 )
                 | ( static_cast<uint64_t>( head.at( 6 ) ) << 8 ) | static_cast<uint64_t>( head.at( 7 ) );
    return receive( Strong::pair( Strong::pub( n ), body ) );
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
