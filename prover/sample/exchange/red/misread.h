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
    peer = 0;
  }

  /* The head of the count n, written into out: eight bytes, most significant first (the codec of
     head.h). What a wire end sends has its head written here, by the end's own code. */
  void write_head( uint64_t n, Strong::subarray<unsigned char*> out ) noexcept
  {
    if ( out.size() < 8 ) {
      return;
    }
    out.set( 0, static_cast<unsigned char>( n >> 56 ) );
    out.set( 1, static_cast<unsigned char>( n >> 48 ) );
    out.set( 2, static_cast<unsigned char>( n >> 40 ) );
    out.set( 3, static_cast<unsigned char>( n >> 32 ) );
    out.set( 4, static_cast<unsigned char>( n >> 24 ) );
    out.set( 5, static_cast<unsigned char>( n >> 16 ) );
    out.set( 6, static_cast<unsigned char>( n >> 8 ) );
    out.set( 7, static_cast<unsigned char>( n ) );
  }

  Strong::Term receive( uint64_t from, const Strong::Term& got ) noexcept
  {
    Strong::Term nonce = Strong::first( got );
    Strong::Term sealed = Strong::second( got );
    if ( Strong::is_pub( nonce ) && Strong::opens( key, nonce, sealed ) ) {
      uint64_t n = Strong::number( nonce );
      if ( n >= next && n < UINT64_MAX ) {
        kept = Strong::opened( key, nonce, sealed );
        next = n + 1;
        peer = from;
      }
    }
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  /* A datagram as it comes: its head, eight bytes in the clear, read as the count beside the body;
     then as receive, and what that sends written as a datagram. */
  Strong::Term take( uint64_t from, Strong::fixed<8> head, const Strong::Term& body, Strong::subarray<unsigned char*> out ) noexcept
  {
    uint64_t n = ( static_cast<uint64_t>( head.at( 7 ) ) << 56 ) | ( static_cast<uint64_t>( head.at( 6 ) ) << 48 )
                 | ( static_cast<uint64_t>( head.at( 5 ) ) << 40 ) | ( static_cast<uint64_t>( head.at( 4 ) ) << 32 )
                 | ( static_cast<uint64_t>( head.at( 3 ) ) << 24 ) | ( static_cast<uint64_t>( head.at( 2 ) ) << 16 )
                 | ( static_cast<uint64_t>( head.at( 1 ) ) << 8 ) | static_cast<uint64_t>( head.at( 0 ) );   /* (the fault) */
    Strong::Term t = receive( from, Strong::pair( Strong::pub( n ), body ) );
    write_head( Strong::number( Strong::first( t ) ), out );
    return Strong::second( t );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  /* What act sends, as a datagram. */
  Strong::Term send( const Strong::Term& given, Strong::subarray<unsigned char*> out ) noexcept
  {
    Strong::Term t = act( given );
    write_head( Strong::number( Strong::first( t ) ), out );
    return Strong::second( t );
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
  bool operator==( const Misread& ) const noexcept = default;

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
