/* trusted/frames.h run over a stand-in cipher (NOT a cipher: its "tag" is a checksum of nonce and
   payload, and it hides nothing), through `take` and `act` alone, as a program uses it, to see its
   contract hold in bytes: a frame an end gave back opens to what it gave; a byte changed anywhere, a
   frame too short, or one sealed under another nonce than its head's, is handed to the end as pub( 0 );
   an end that sends nothing writes nothing. Exit 0 when all hold. With an argument: hands `act` a
   public term, which must end the process (frames/check.sh). */
#include <cstdio>
#include <cstring>

#include "../trusted/frames.h"

using Strong::subarray;

struct Stand {
  static constexpr uint64_t TAG = 2;
  static uint16_t sum( uint64_t n, subarray<const unsigned char*> p, uint64_t k )
  {
    uint16_t s = 7;
    for ( int i = 0; i < 8; i++ )
      s = static_cast<uint16_t>( s * 131 + ( ( n >> ( 8 * i ) ) & 0xFF ) );
    for ( uint64_t i = 0; i < k; i++ )
      s = static_cast<uint16_t>( s * 131 + p.at( i ) );
    return s;
  }
  bool seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept
  {
    for ( uint64_t i = 0; i < plain.size(); i++ )
      out.set( i, plain.at( i ) );
    uint16_t s = sum( n, plain, plain.size() );
    out.set( plain.size(), static_cast<unsigned char>( s >> 8 ) );
    out.set( plain.size() + 1, static_cast<unsigned char>( s ) );
    return true;
  }
  bool open( uint64_t n, subarray<const unsigned char*> in, subarray<unsigned char*> plain ) const noexcept
  {
    uint64_t k = in.size() - TAG;
    uint16_t s = sum( n, in, k );
    if ( in.at( k ) != static_cast<unsigned char>( s >> 8 ) || in.at( k + 1 ) != static_cast<unsigned char>( s ) )
      return false;
    for ( uint64_t i = 0; i < k; i++ )
      plain.set( i, in.at( i ) );
    return true;
  }
};

/* An end that gives back what it is told to, and keeps what it is handed. */
struct Echo {
  Strong::Term next = Strong::pub( 0 );
  Strong::Term got = Strong::pub( 7 );
  uint64_t from = 0;
  Strong::Term act( const Strong::Term& ) noexcept { return next; }
  Strong::Term receive( uint64_t f, const Strong::Term& g ) noexcept
  {
    from = f;
    got = g;
    return Strong::pub( 0 );
  }
};

typedef Strong::Frames<Stand> F;
static int bad = 0;
static void expect( bool ok, const char* what )
{
  if ( !ok ) {
    std::printf( "FAIL: %s\n", what );
    bad = 1;
  }
}

int main( int argc, char** )
{
  F f{ Stand() };
  Echo e;
  if ( argc > 1 ) {
    /* (frames/check.sh) A user's value that is not a secret atom: the process must end here. */
    unsigned char o[256];
    e.next = Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
    f.act( e, Strong::pub( 1 ), subarray<unsigned char*>( o, sizeof o ) );
    std::printf( "FAIL: a public term handed to act was sealed\n" );
    return 0;
  }
  const Strong::Term payload = Strong::pair( Strong::Term::make( Strong::Term::SECRET, 3 ), Strong::pub( 9 ) );
  e.next = Strong::pair( Strong::pub( 0x0102030405060708u ), payload );
  unsigned char frame[256];
  uint64_t len = f.act( e, Strong::Term::make( Strong::Term::SECRET, 1 ), subarray<unsigned char*>( frame, sizeof frame ) );
  /* the payload's bytes: a pair (1), then a secret (1 + 8), then a pub (1 + 8) */
  expect( len == F::HEAD + 19 + F::TAG, "act gives the frame's length" );
  expect( frame[0] == 1 && frame[7] == 8, "the head is the nonce, most significant first" );
  unsigned char out[256];
  expect( f.take( e, 5, subarray<const unsigned char*>( frame, len ), subarray<unsigned char*>( out, sizeof out ) ) == 0,
          "an end that sends nothing: 0" );
  expect( e.from == 5 && e.got == Strong::pair( Strong::pub( 0x0102030405060708u ), payload ), "a frame opens to what was sealed, with its nonce" );
  for ( uint64_t i = 0; i < len; i++ ) {
    unsigned char g[256];
    std::memcpy( g, frame, len );
    g[i] ^= 0x20;
    e.got = Strong::pub( 7 );
    f.take( e, 1, subarray<const unsigned char*>( g, len ), subarray<unsigned char*>( out, sizeof out ) );
    expect( e.got == Strong::pub( 0 ), "a byte changed: the end is handed pub( 0 )" );
  }
  e.got = Strong::pub( 7 );
  f.take( e, 1, subarray<const unsigned char*>( frame, F::HEAD + 1 ), subarray<unsigned char*>( out, sizeof out ) );
  expect( e.got == Strong::pub( 0 ), "a frame too short: pub( 0 )" );
  /* Misframing: the head says one nonce, the bytes are sealed under the next. */
  unsigned char g[256];
  std::memcpy( g, frame, len );
  g[7] = 9;
  e.got = Strong::pub( 7 );
  f.take( e, 1, subarray<const unsigned char*>( g, len ), subarray<unsigned char*>( out, sizeof out ) );
  expect( e.got == Strong::pub( 0 ), "a misframed frame: pub( 0 )" );
  e.next = Strong::pub( 3 );
  std::memset( out, 0xAA, sizeof out );
  expect( f.act( e, Strong::Term::make( Strong::Term::SECRET, 1 ), subarray<unsigned char*>( out, sizeof out ) ) == 0 && out[0] == 0xAA, "nothing to send: 0, nothing written" );
  if ( !bad ) std::printf( "frames run: every case held\n" );
  return bad;
}
