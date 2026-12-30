/*
  QUEUE 103, planted beside the fresh review's F1: the sample's receiver with a public forget(),
  which sets back the least count it takes next. Receive, forget, receive the same term again keeps
  it again, and moves where it replies; a_term_again_changes_nothing was PROVED on 1969225, as the
  runs are of the steps alone. Refused since (exchange.py, others_keep).

  prover sample: the other end of the exchange in sender.h. It opens a term sealed under the key it
  shares with the sender whose nonce is the count beside it, if that count is not behind the next it
  expects, and keeps what it opened, and the address it came from, where it replies (docs/QUEUE.md
  item 56, G3: the address is the network's to write, so it moves only with a count it has not
  taken). It holds the key only as a handle of the cipher (Strong::Cipher, G4), and opens in place
  what it is lent. Anything else, it leaves as it was. It sends nothing: pair( pub( 0 ), pub( 0 ) ),
  which tells the network nothing.

  As a wire end (Network.Wire): `take` reads a datagram's head itself, and `send` sends what `act`
  sends; each writes the head of what it sends itself (`write_head`), and gives back the body.
*/
#include <cstdint>

#include "../../strong/subarray.h"
#include "../../strong/term.h"

namespace Post {

class Receiver
{
public:
  Receiver() noexcept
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
      uint64_t n = Strong::number( nonce );
      if ( n >= next && n < UINT64_MAX ) {
        bool ok = cipher.open( n, body );
        if ( ok ) {
          kept = body;
          next = n + 1;
          peer = from;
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

  /* The least count it takes next, set back to 0. */
  void forget() noexcept
  {
    next = 0;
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
  bool operator==( const Receiver& ) const noexcept = default;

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

}
