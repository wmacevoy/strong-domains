/* The draft wrapper (../trusted/frames.h) run once over a stand-in cipher (NOT a cipher: its "tag"
   is a checksum of nonce and payload, and it hides nothing), to see its contract hold in bytes: a
   frame opens to what was sealed; a byte changed anywhere, a frame too short, too long or under
   another nonce does not, and leaves the payload window all zeros; a seal that does not fit writes
   zeros and gives 0. Exit 0 when all hold. */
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

typedef Strong::Frames<Stand, 16> F;
static int bad = 0;
static void expect( bool ok, const char* what )
{
  if ( !ok ) {
    std::printf( "FAIL: %s\n", what );
    bad = 1;
  }
}
static bool zeros( const unsigned char* p, uint64_t n )
{
  for ( uint64_t i = 0; i < n; i++ )
    if ( p[i] ) return false;
  return true;
}

int main()
{
  F f{ Stand() };
  const unsigned char msg[5] = { 'h', 'e', 'l', 'l', 'o' };
  unsigned char frame[F::MAX_FRAME], plain[F::MAX_PLAIN];
  subarray<const unsigned char*> m( msg, 5 );
  uint64_t len = f.seal( 0x0102030405060708u, m, subarray<unsigned char*>( frame, sizeof frame ) );
  expect( len == F::HEAD + 5 + F::TAG, "seal gives the frame's length" );
  expect( frame[0] == 1 && frame[7] == 8, "the head is the nonce, most significant first" );
  uint64_t n = 0, k = 0;
  bool ok = f.open( subarray<const unsigned char*>( frame, len ), n, subarray<unsigned char*>( plain, sizeof plain ), k );
  expect( ok && n == 0x0102030405060708u && k == 5 && std::memcmp( plain, msg, 5 ) == 0, "a frame opens to what was sealed" );
  for ( uint64_t i = 0; i < len; i++ ) {
    unsigned char g[F::MAX_FRAME];
    std::memcpy( g, frame, len );
    g[i] ^= 0x20;
    std::memset( plain, 0xAA, sizeof plain );
    ok = f.open( subarray<const unsigned char*>( g, len ), n, subarray<unsigned char*>( plain, sizeof plain ), k );
    expect( !ok && n == 0 && k == 0 && zeros( plain, sizeof plain ), "a byte changed: refused, nothing reaches the end" );
  }
  ok = f.open( subarray<const unsigned char*>( frame, F::HEAD + 1 ), n, subarray<unsigned char*>( plain, sizeof plain ), k );
  expect( !ok && zeros( plain, sizeof plain ), "a frame too short: refused" );
  /* Misframing (Red.lean): the head says one nonce, the bytes are sealed under the next. */
  unsigned char g[F::MAX_FRAME];
  std::memcpy( g, frame, len );
  Stand().seal( 0x0102030405060709u, m, subarray<unsigned char*>( g + F::HEAD, 5 + F::TAG ) );
  ok = f.open( subarray<const unsigned char*>( g, len ), n, subarray<unsigned char*>( plain, sizeof plain ), k );
  expect( !ok, "a misframed frame: refused" );
  unsigned char small[F::HEAD + 5];
  std::memset( small, 0xAA, sizeof small );
  len = f.seal( 1, m, subarray<unsigned char*>( small, sizeof small ) );
  expect( len == 0 && zeros( small, sizeof small ), "a seal that does not fit: 0, and zeros" );
  len = f.seal( UINT64_MAX, m, subarray<unsigned char*>( frame, sizeof frame ) );
  expect( len == 0, "the last nonce is refused" );
  if ( !bad ) std::printf( "frames run: every case held\n" );
  return bad;
}
