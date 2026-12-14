/*
  prover sample, a red case (G1, docs/QUEUE.md item 56): the sender of ../sender.h with one fault, it
  writes the head of what it sends least significant byte first, where the codec (../head.h) reads
  it most significant first. Of terms it is the sender; of datagrams it is not: the head it writes
  of the count 1 is read as 2^56 (prover/exchange/). The sample's sender, before its head was its
  own code, could not have this fault: the codec wrote every head.
*/
#include <cstdint>

#include "../../strong/subarray.h"
#include "../../strong/term.h"

class Miswrite
{
public:
  Miswrite() noexcept
  {
    key = Strong::key();
    count = 0;
  }

  /* The head of the count n, written into out: eight bytes, most significant first (the codec of
     head.h). What a wire end sends has its head written here, by the end's own code. */
  void write_head( uint64_t n, Strong::subarray<unsigned char*> out ) noexcept
  {
    if ( out.size() < 8 ) {
      return;
    }
    out.set( 7, static_cast<unsigned char>( n >> 56 ) );
    out.set( 6, static_cast<unsigned char>( n >> 48 ) );
    out.set( 5, static_cast<unsigned char>( n >> 40 ) );
    out.set( 4, static_cast<unsigned char>( n >> 32 ) );
    out.set( 3, static_cast<unsigned char>( n >> 24 ) );
    out.set( 2, static_cast<unsigned char>( n >> 16 ) );
    out.set( 1, static_cast<unsigned char>( n >> 8 ) );
    out.set( 0, static_cast<unsigned char>( n ) );   /* (the fault: each byte at 7 - i) */
  }

  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( count == UINT64_MAX ) {
      return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
    }
    Strong::Term nonce = Strong::pub( count );
    count = count + 1;
    return Strong::pair( nonce, Strong::seal( key, nonce, given ) );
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

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Term key;
  uint64_t count;
};
