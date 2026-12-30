/*
  prover sample: one end of an exchange (docs/PROPOSAL_protocol-claims.md). It seals what its user
  gives it under the key it shares with the receiver, with its count as the nonce, and sends the
  count beside it. It holds the key only as a handle of the cipher (Strong::Cipher, G4), and seals in
  place what it is lent. Read by the generator as Network.End: `act` is what it does when its user hands it
  something to send, `receive` when the network hands it a term (it ignores every one). When it has
  nothing to say it sends pair( pub( 0 ), pub( 0 ) ): a count of 0 beside nothing, which tells the
  network nothing, and is a datagram as any other.

  As a wire end (Network.Wire): `take` is handed a datagram, and `send` sends what `act` sends; each
  writes the head of what it sends itself (`write_head`), and gives back the body.

  Its count stops at its last value rather than wrap: past it, a nonce would come again, and the
  network would have two terms sealed under one key and nonce.
*/
#include <cstdint>

#include "../strong/subarray.h"
#include "../strong/term.h"

namespace Post {

class Sender
{
public:
  Sender() noexcept
  {
    cipher = Strong::Cipher();
    count = 0;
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

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  /* A datagram: it takes none, as receive. */
  Strong::Term take( [[maybe_unused]] Strong::fixed<8> head, const Strong::Term& body, Strong::subarray<unsigned char*> out ) noexcept
  {
    Strong::Term t = receive( body );
    write_head( Strong::number( Strong::first( t ) ), out );
    return Strong::second( t );
  }

  /* What act sends, as a datagram: the head of its count written into out, and the body given back. */
  Strong::Term send( const Strong::Term& given, Strong::subarray<unsigned char*> out ) noexcept
  {
    Strong::Term t = act( given );
    write_head( Strong::number( Strong::first( t ) ), out );
    return Strong::second( t );
  }

private:
  Strong::Term sealed( uint64_t n, const Strong::Term& t ) const noexcept
  {
    Strong::Term body = t;
    cipher.seal( n, body );
    return body;
  }

public:
  /* Const, and seals by a private method: what it gives back is sealed under the key, with any
     nonce its user names (the Fable review of 2cf947c, finding 7, planted: the cipher reached through
     a call). */
  Strong::Term stamp( uint64_t n, const Strong::Term& t ) const noexcept
  {
    return sealed( n, t );
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t count;
};

}
