/* Red (docs/reviews/2026-12-15-fresh-review-frames-opaque.md, N2; the reviewer's, seen passing before the fix): Strong::Frames is copyable, so its "never one nonce twice" (frames.h:32-34, 161) is
   per copy: the codec (a copy of it, holding the same key) is handed nonce 0 twice when the first seal
   fails after the library had it. */
#include <cstdio>
#include "../trusted/frames.h"
using namespace Strong;
static int handed0 = 0;
static bool fail = true;
struct Rec {
  bool seal( uint64_t n, const Term&, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    if ( n == 0 ) handed0++;
    if ( fail ) return false;            /* (the library used n, then failed) */
    out.set( 0, static_cast<unsigned char>( n ) ); len = 1; return true;
  }
  Opened open( subarray<const unsigned char*>, subarray<unsigned char*>, uint64_t&, Term& ) const noexcept { return Opened::NO; }
};
struct End {
  uint64_t count = 0;
  Term act_gives( const Term& ) const noexcept { return pair( pub( count ), pub( 0 ) ); }
  void act( const Term& ) noexcept { count++; }
  Term receive_gives( const Term& ) const noexcept { return pub( 0 ); }
  void receive( const Term& ) noexcept {}
};
int main()
{
  const Rec c{};
  Frames<Rec> w1( c );
  Frames<Rec> w2 = w1;                    /* compiles: the wrapper, its codec and its next nonce copied */
  End e;
  unsigned char b[16];
  uint64_t len = 0;
  bool a = w1.act( e, Term::make( Term::SECRET, 1 ), subarray<unsigned char*>( b, 16 ), len );
  fail = false;
  bool c = w2.act( e, Term::make( Term::SECRET, 2 ), subarray<unsigned char*>( b, 16 ), len );
  std::printf( "first %d, second %d, nonce 0 handed %d times\n", a, c, handed0 );
  return handed0 == 2 ? 0 : 1;
}
