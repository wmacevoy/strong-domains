/*
  prover sample: a payload codec of a protocol's own layout, as an adopter hands Strong::Frames one
  (trusted/frames.h, THE CODEC). The plaintext is two numbers, eight bytes each, most significant
  first, followed by a fragment of variable length: the user's value `secret( k )` (k from 1) as its
  bytes most significant first, with no leading zero byte (one to eight bytes). Its term is
  pair( pub( a ), pair( pub( b ), secret( k ) ) ); any other term has no bytes, and any other bytes
  are no term's. Its meaning is `Fields.pe` and `Fields.pd` (frames/Fields.lean), where its two laws,
  what is written is read back and what is read is what was written of it, are proved (`Fields.laws`);
  that these lines are those functions is read by a person, and run (frames/run.cpp).
*/
#include <cstdint>

#include "../strong/subarray.h"
#include "../strong/term.h"

class Fields
{
public:
  /* p's bytes at the start of out, their length in len; false if p has none or they do not fit. */
  static bool write( const Strong::Term& p, Strong::subarray<unsigned char*> out, uint64_t& len ) noexcept
  {
    len = 0;
    if ( p.kind() != Strong::Term::PAIR || p.part( 0 ).kind() != Strong::Term::PUB || p.part( 1 ).kind() != Strong::Term::PAIR )
      return false;
    const Strong::Term& rest = p.part( 1 );
    if ( rest.part( 0 ).kind() != Strong::Term::PUB || rest.part( 1 ).kind() != Strong::Term::SECRET || rest.part( 1 ).n() == 0 )
      return false;
    uint64_t k = rest.part( 1 ).n();
    uint64_t f = 8;
    while ( ( k >> ( 8 * ( f - 1 ) ) ) == 0 )
      f--;
    if ( out.size() < 16 + f )
      return false;
    put( out, 0, 8, p.part( 0 ).n() );
    put( out, 8, 8, rest.part( 0 ).n() );
    put( out, 16, f, k );
    len = 16 + f;
    return true;
  }

  /* The term whose bytes are all of in; false if in is no term's bytes. */
  static bool read( Strong::subarray<const unsigned char*> in, Strong::Term& p ) noexcept
  {
    if ( in.size() < 17 || in.size() > 24 || in.at( 16 ) == 0 )
      return false;
    uint64_t a = get( in, 0, 8 );
    uint64_t b = get( in, 8, 8 );
    uint64_t k = get( in, 16, in.size() - 16 );
    p = Strong::pair( Strong::pub( a ), Strong::pair( Strong::pub( b ), Strong::Term::make( Strong::Term::SECRET, k ) ) );
    return true;
  }

private:
  /* The low n bytes of v, most significant first, from i. */
  static void put( Strong::subarray<unsigned char*> out, uint64_t i, uint64_t n, uint64_t v ) noexcept
  {
    for ( uint64_t j = 0; j < n; j++ )
      out.set( i + j, static_cast<unsigned char>( v >> ( 8 * ( n - 1 - j ) ) ) );
  }

  static uint64_t get( Strong::subarray<const unsigned char*> in, uint64_t i, uint64_t n ) noexcept
  {
    uint64_t v = 0;
    for ( uint64_t j = 0; j < n; j++ )
      v = ( v << 8 ) | in.at( i + j );
    return v;
  }
};
