/*
  prover sample: a payload codec of a protocol's own layout, as an adopter hands Strong::Frames one
  (trusted/frames.h, THE CODEC). The plaintext is two numbers, eight bytes each, most significant
  first, followed by a fragment of variable length: the user's value `secret( k )` (k from 1) as its
  bytes most significant first, with no leading zero byte (one to eight bytes). Its term is
  pair( pub( a ), pair( pub( b ), secret( k ) ) ); any other term has no bytes, and any other bytes
  are no term's. Its meaning is `Fields.pe` and `Fields.pd` (frames/Fields.lean), where its two laws
  are proved (`Fields.laws`). This class is read by the generator (a domain, as Head is), and its
  model is proved to BE pe and pd (`Frames.Codes`, frames/FieldsCode.lean; the second review, 4):
  so the laws are of the code that runs.
*/
#include <cstdint>

#include "../strong/subarray.h"
#include "../strong/term.h"

class Fields
{
public:
  Fields() noexcept
  {
    unused = 0;
  }

  /* Whether p has bytes: pair( pub( a ), pair( pub( b ), secret( k ) ) ). */
  bool has( const Strong::Term& p ) const noexcept
  {
    if ( !Strong::is_pair( p ) || !Strong::is_pub( Strong::first( p ) ) ) {
      return false;
    }
    Strong::Term rest = Strong::second( p );
    return Strong::is_pair( rest ) && Strong::is_pub( Strong::first( rest ) ) && Strong::is_secret( Strong::second( rest ) );
  }

  /* The length of p's bytes, p having bytes: sixteen, then the fragment's, one to eight. */
  uint64_t size( const Strong::Term& p ) const noexcept
  {
    uint64_t k = Strong::secret_number( Strong::second( Strong::second( p ) ) );
    if ( ( k >> 56 ) != 0 ) {
      return 24;
    }
    if ( ( k >> 48 ) != 0 ) {
      return 23;
    }
    if ( ( k >> 40 ) != 0 ) {
      return 22;
    }
    if ( ( k >> 32 ) != 0 ) {
      return 21;
    }
    if ( ( k >> 24 ) != 0 ) {
      return 20;
    }
    if ( ( k >> 16 ) != 0 ) {
      return 19;
    }
    if ( ( k >> 8 ) != 0 ) {
      return 18;
    }
    return 17;
  }

  /* v's eight bytes into out from i, most significant first, if they fit; else nothing written. */
  void put( Strong::subarray<unsigned char*> out, uint64_t i, uint64_t v ) const noexcept
  {
    if ( out.size() < 8 || i > out.size() - 8 ) {
      return;
    }
    out.set( i + 0, static_cast<unsigned char>( v >> 56 ) );
    out.set( i + 1, static_cast<unsigned char>( v >> 48 ) );
    out.set( i + 2, static_cast<unsigned char>( v >> 40 ) );
    out.set( i + 3, static_cast<unsigned char>( v >> 32 ) );
    out.set( i + 4, static_cast<unsigned char>( v >> 24 ) );
    out.set( i + 5, static_cast<unsigned char>( v >> 16 ) );
    out.set( i + 6, static_cast<unsigned char>( v >> 8 ) );
    out.set( i + 7, static_cast<unsigned char>( v ) );
  }

  /* The fragment of k, its last byte at out's last, if out is seventeen to twenty-four bytes; else nothing
     written (one block for each length: each is one path to prove). */
  void put_fragment( Strong::subarray<unsigned char*> out, uint64_t k ) const noexcept
  {
    if ( out.size() == 17 ) {
      out.set( 16, static_cast<unsigned char>( k ) );
      return;
    }
    if ( out.size() == 18 ) {
      out.set( 16, static_cast<unsigned char>( k >> 8 ) );
      out.set( 17, static_cast<unsigned char>( k ) );
      return;
    }
    if ( out.size() == 19 ) {
      out.set( 16, static_cast<unsigned char>( k >> 16 ) );
      out.set( 17, static_cast<unsigned char>( k >> 8 ) );
      out.set( 18, static_cast<unsigned char>( k ) );
      return;
    }
    if ( out.size() == 20 ) {
      out.set( 16, static_cast<unsigned char>( k >> 24 ) );
      out.set( 17, static_cast<unsigned char>( k >> 16 ) );
      out.set( 18, static_cast<unsigned char>( k >> 8 ) );
      out.set( 19, static_cast<unsigned char>( k ) );
      return;
    }
    if ( out.size() == 21 ) {
      out.set( 16, static_cast<unsigned char>( k >> 32 ) );
      out.set( 17, static_cast<unsigned char>( k >> 24 ) );
      out.set( 18, static_cast<unsigned char>( k >> 16 ) );
      out.set( 19, static_cast<unsigned char>( k >> 8 ) );
      out.set( 20, static_cast<unsigned char>( k ) );
      return;
    }
    if ( out.size() == 22 ) {
      out.set( 16, static_cast<unsigned char>( k >> 40 ) );
      out.set( 17, static_cast<unsigned char>( k >> 32 ) );
      out.set( 18, static_cast<unsigned char>( k >> 24 ) );
      out.set( 19, static_cast<unsigned char>( k >> 16 ) );
      out.set( 20, static_cast<unsigned char>( k >> 8 ) );
      out.set( 21, static_cast<unsigned char>( k ) );
      return;
    }
    if ( out.size() == 23 ) {
      out.set( 16, static_cast<unsigned char>( k >> 48 ) );
      out.set( 17, static_cast<unsigned char>( k >> 40 ) );
      out.set( 18, static_cast<unsigned char>( k >> 32 ) );
      out.set( 19, static_cast<unsigned char>( k >> 24 ) );
      out.set( 20, static_cast<unsigned char>( k >> 16 ) );
      out.set( 21, static_cast<unsigned char>( k >> 8 ) );
      out.set( 22, static_cast<unsigned char>( k ) );
      return;
    }
    if ( out.size() == 24 ) {
      out.set( 16, static_cast<unsigned char>( k >> 56 ) );
      out.set( 17, static_cast<unsigned char>( k >> 48 ) );
      out.set( 18, static_cast<unsigned char>( k >> 40 ) );
      out.set( 19, static_cast<unsigned char>( k >> 32 ) );
      out.set( 20, static_cast<unsigned char>( k >> 24 ) );
      out.set( 21, static_cast<unsigned char>( k >> 16 ) );
      out.set( 22, static_cast<unsigned char>( k >> 8 ) );
      out.set( 23, static_cast<unsigned char>( k ) );
      return;
    }
  }

  /* p's bytes into out, when p has bytes and out is size( p ) bytes; else nothing written. */
  void write( const Strong::Term& p, Strong::subarray<unsigned char*> out ) const noexcept
  {
    if ( !has( p ) || out.size() != size( p ) ) {
      return;
    }
    put( out, 0, Strong::number( Strong::first( p ) ) );
    put( out, 8, Strong::number( Strong::first( Strong::second( p ) ) ) );
    put_fragment( out, Strong::secret_number( Strong::second( Strong::second( p ) ) ) );
  }

  /* Whether in is some payload's bytes: seventeen to twenty-four, the fragment's first not zero. */
  bool reads( Strong::subarray<const unsigned char*> in ) const noexcept
  {
    return in.size() >= 17 && in.size() <= 24 && in.at( 16 ) != 0;
  }

  /* The eight bytes of in from i, most significant first; 0 if in has not eight from i. */
  uint64_t word( Strong::subarray<const unsigned char*> in, uint64_t i ) const noexcept
  {
    if ( in.size() < 8 || i > in.size() - 8 ) {
      return 0;
    }
    return ( static_cast<uint64_t>( in.at( i + 0 ) ) << 56 ) | ( static_cast<uint64_t>( in.at( i + 1 ) ) << 48 ) | ( static_cast<uint64_t>( in.at( i + 2 ) ) << 40 ) | ( static_cast<uint64_t>( in.at( i + 3 ) ) << 32 ) | ( static_cast<uint64_t>( in.at( i + 4 ) ) << 24 ) | ( static_cast<uint64_t>( in.at( i + 5 ) ) << 16 ) | ( static_cast<uint64_t>( in.at( i + 6 ) ) << 8 ) | static_cast<uint64_t>( in.at( i + 7 ) );
  }

  /* The fragment, in's bytes from 16, most significant first; 0 if in is not seventeen to twenty-four bytes
     (one return for each length: each is one path to prove). */
  uint64_t fragment( Strong::subarray<const unsigned char*> in ) const noexcept
  {
    if ( in.size() == 17 ) {
      return static_cast<uint64_t>( in.at( 16 ) );
    }
    if ( in.size() == 18 ) {
      return ( static_cast<uint64_t>( in.at( 16 ) ) << 8 ) | static_cast<uint64_t>( in.at( 17 ) );
    }
    if ( in.size() == 19 ) {
      return ( static_cast<uint64_t>( in.at( 16 ) ) << 16 ) | ( static_cast<uint64_t>( in.at( 17 ) ) << 8 ) | static_cast<uint64_t>( in.at( 18 ) );
    }
    if ( in.size() == 20 ) {
      return ( static_cast<uint64_t>( in.at( 16 ) ) << 24 ) | ( static_cast<uint64_t>( in.at( 17 ) ) << 16 ) | ( static_cast<uint64_t>( in.at( 18 ) ) << 8 ) | static_cast<uint64_t>( in.at( 19 ) );
    }
    if ( in.size() == 21 ) {
      return ( static_cast<uint64_t>( in.at( 16 ) ) << 32 ) | ( static_cast<uint64_t>( in.at( 17 ) ) << 24 ) | ( static_cast<uint64_t>( in.at( 18 ) ) << 16 ) | ( static_cast<uint64_t>( in.at( 19 ) ) << 8 ) | static_cast<uint64_t>( in.at( 20 ) );
    }
    if ( in.size() == 22 ) {
      return ( static_cast<uint64_t>( in.at( 16 ) ) << 40 ) | ( static_cast<uint64_t>( in.at( 17 ) ) << 32 ) | ( static_cast<uint64_t>( in.at( 18 ) ) << 24 ) | ( static_cast<uint64_t>( in.at( 19 ) ) << 16 ) | ( static_cast<uint64_t>( in.at( 20 ) ) << 8 ) | static_cast<uint64_t>( in.at( 21 ) );
    }
    if ( in.size() == 23 ) {
      return ( static_cast<uint64_t>( in.at( 16 ) ) << 48 ) | ( static_cast<uint64_t>( in.at( 17 ) ) << 40 ) | ( static_cast<uint64_t>( in.at( 18 ) ) << 32 ) | ( static_cast<uint64_t>( in.at( 19 ) ) << 24 ) | ( static_cast<uint64_t>( in.at( 20 ) ) << 16 ) | ( static_cast<uint64_t>( in.at( 21 ) ) << 8 ) | static_cast<uint64_t>( in.at( 22 ) );
    }
    if ( in.size() == 24 ) {
      return ( static_cast<uint64_t>( in.at( 16 ) ) << 56 ) | ( static_cast<uint64_t>( in.at( 17 ) ) << 48 ) | ( static_cast<uint64_t>( in.at( 18 ) ) << 40 ) | ( static_cast<uint64_t>( in.at( 19 ) ) << 32 ) | ( static_cast<uint64_t>( in.at( 20 ) ) << 24 ) | ( static_cast<uint64_t>( in.at( 21 ) ) << 16 ) | ( static_cast<uint64_t>( in.at( 22 ) ) << 8 ) | static_cast<uint64_t>( in.at( 23 ) );
    }
    return 0;
  }

  /* The payload whose bytes are in, when reads( in ); else pub( 0 ). */
  Strong::Term read( Strong::subarray<const unsigned char*> in ) const noexcept
  {
    if ( !reads( in ) ) {
      return Strong::pub( 0 );
    }
    return Strong::pair( Strong::pub( word( in, 0 ) ), Strong::pair( Strong::pub( word( in, 8 ) ), Strong::secret( fragment( in ) ) ) );
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint8_t unused;
};
