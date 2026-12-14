/*
  prover sample, a red case (G3, docs/QUEUE.md item 56): the receiver of ../receiver.h with one
  fault, it moves where it replies to the address of any count it is handed, before it looks
  whether it takes it. A term sent again from another address moves where its replies go. Not
  proved: what is proved of it is the attack (prover/exchange/).
*/
#include <cstdint>

#include "../../strong/subarray.h"
#include "../../strong/term.h"

class Roaming
{
public:
  Roaming() noexcept
  {
    cipher = Strong::Cipher();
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
    Strong::Term body = Strong::second( got );
    if ( Strong::is_pub( nonce ) ) {
      peer = from;   /* (the fault: it moves where it replies before it looks whether it takes the count) */
      uint64_t n = Strong::number( nonce );
      if ( n >= next && n < UINT64_MAX ) {
        bool ok = cipher.open( n, body );
        if ( ok ) {
          kept = body;
          next = n + 1;
        }
      }
    }
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  /* A datagram as it comes: its head, eight bytes in the clear, read as the count beside the body,
     most significant byte first (the codec of head.h); then as receive, and what that sends written
     as a datagram: its head into out, its body given back. */
  Strong::Term take( uint64_t from, Strong::fixed<8> head, const Strong::Term& body, Strong::subarray<unsigned char*> out ) noexcept
  {
    uint64_t n = ( static_cast<uint64_t>( head.at( 0 ) ) << 56 ) | ( static_cast<uint64_t>( head.at( 1 ) ) << 48 )
                 | ( static_cast<uint64_t>( head.at( 2 ) ) << 40 ) | ( static_cast<uint64_t>( head.at( 3 ) ) << 32 )
                 | ( static_cast<uint64_t>( head.at( 4 ) ) << 24 ) | ( static_cast<uint64_t>( head.at( 5 ) ) << 16 )
                 | ( static_cast<uint64_t>( head.at( 6 ) ) << 8 ) | static_cast<uint64_t>( head.at( 7 ) );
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

  /* Where it replies: the address the last term it kept came from, 0 before any. */
  uint64_t replies_to() const noexcept
  {
    return peer;
  }

  /* Compared whole: every field the same (docs/QUEUE.md item 56, G5). */
  bool operator==( const Roaming& ) const noexcept = default;

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t next;
  Strong::Term kept;
  uint64_t peer;
};
