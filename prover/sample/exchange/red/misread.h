/*
  prover sample, a red case: the receiver of ../receiver.h with one fault, it reads a datagram's
  head least significant byte first, where the codec (../head.h) and the sender write it most
  significant first. Of terms it is the receiver; of datagrams it is not: handed the head of the
  count 1, it reads 2^56, and does not open what was sealed with 1 (prover/exchange/).
*/
#include <cstdint>

#include "../../strong/subarray.h"
#include "../../strong/term.h"

class Misread
{
public:
  Misread() noexcept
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

  /* A datagram as it comes: its head, eight bytes in the clear, read as the count beside the body;
     then as receive. */
  Strong::Term take( Strong::fixed<8> head, const Strong::Term& body ) noexcept
  {
    uint64_t n = ( static_cast<uint64_t>( head.at( 7 ) ) << 56 ) | ( static_cast<uint64_t>( head.at( 6 ) ) << 48 )
                 | ( static_cast<uint64_t>( head.at( 5 ) ) << 40 ) | ( static_cast<uint64_t>( head.at( 4 ) ) << 32 )
                 | ( static_cast<uint64_t>( head.at( 3 ) ) << 24 ) | ( static_cast<uint64_t>( head.at( 2 ) ) << 16 )
                 | ( static_cast<uint64_t>( head.at( 1 ) ) << 8 ) | static_cast<uint64_t>( head.at( 0 ) );   /* (the fault) */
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
