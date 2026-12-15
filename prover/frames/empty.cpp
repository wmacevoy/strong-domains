/* Red (docs/reviews/2026-12-15-fresh-review-frames-opaque.md, N1; the reviewer's, seen passing before the fix): a frame codec that keeps Frames.Laws but writes an empty frame for (n 0, payload pub 0)
   (opn [] = (0, pub 0); no other frame written). frames.h's act gives true, len 0 ("nothing to
   send"), and commits the end's step; Frames.bytes has the frame sent, so `seen` holds sealed 0 (pub 0). */
#include <cstdio>
#include "../trusted/frames.h"
using namespace Strong;
struct Empty {
  /* (subarray unused for the empty frame) */
  bool seal( uint64_t n, const Term& p, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    if ( n == 0 && p == pub( 0 ) ) { len = 0; return true; }
    return false;     /* frame n p = none of every other: Laws holds exactly */
  }
  Opened open( subarray<const unsigned char*> in, subarray<unsigned char*>, uint64_t& n, Term& p ) const noexcept
  {
    if ( in.size() == 0 ) { n = 0; p = pub( 0 ); return Opened::YES; }
    return Opened::NO;
  }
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
  const Empty c{};
  Frames<Empty> f( c );
  End e;
  unsigned char b[16];
  uint64_t len = 99;
  bool ok = f.act( e, Term::make( Term::SECRET, 1 ), subarray<unsigned char*>( b, 16 ), len );
  std::printf( "act %d len %llu count %llu\n", ok, (unsigned long long)len, (unsigned long long)e.count );
  return ok && len == 0 && e.count == 1 ? 0 : 1;
}
