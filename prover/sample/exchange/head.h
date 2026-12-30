/*
  prover sample: a datagram's head, the eight bytes before its sealed body, laid out in the clear:
  the count, most significant byte first. A codec (docs/PROPOSAL_protocol-claims.md, step 3): what
  it claims (claims/Head.claims.cpp) is that a number written is read back, and that any eight bytes
  are the head written of the number they are read as: so a head and its number are one thing, and
  Network.lean's theorem of a codec (Network.Codec) carries every claim of the exchange's terms to
  its datagrams.
*/
#include <cstdint>

#include "../../trusted/subarray.h"

namespace Post {

typedef Strong::fixed<8> Eight;

class Head
{
public:
  Head() noexcept
  {
    b0 = 0;
    b1 = 0;
    b2 = 0;
    b3 = 0;
    b4 = 0;
    b5 = 0;
    b6 = 0;
    b7 = 0;
  }

  /* The head of the count n. */
  void set( uint64_t n ) noexcept
  {
    b0 = static_cast<uint8_t>( n >> 56 );
    b1 = static_cast<uint8_t>( n >> 48 );
    b2 = static_cast<uint8_t>( n >> 40 );
    b3 = static_cast<uint8_t>( n >> 32 );
    b4 = static_cast<uint8_t>( n >> 24 );
    b5 = static_cast<uint8_t>( n >> 16 );
    b6 = static_cast<uint8_t>( n >> 8 );
    b7 = static_cast<uint8_t>( n );
  }

  /* The head as it came, eight bytes. */
  void load( Eight w ) noexcept
  {
    b0 = w.at( 0 );
    b1 = w.at( 1 );
    b2 = w.at( 2 );
    b3 = w.at( 3 );
    b4 = w.at( 4 );
    b5 = w.at( 5 );
    b6 = w.at( 6 );
    b7 = w.at( 7 );
  }

  /* The count it is the head of. */
  uint64_t number() const noexcept
  {
    return ( static_cast<uint64_t>( b0 ) << 56 ) | ( static_cast<uint64_t>( b1 ) << 48 ) | ( static_cast<uint64_t>( b2 ) << 40 )
           | ( static_cast<uint64_t>( b3 ) << 32 ) | ( static_cast<uint64_t>( b4 ) << 24 ) | ( static_cast<uint64_t>( b5 ) << 16 )
           | ( static_cast<uint64_t>( b6 ) << 8 ) | static_cast<uint64_t>( b7 );
  }

  /* 1 if it is these eight bytes, else 0. */
  uint64_t same( Eight w ) const noexcept
  {
    if ( w.at( 0 ) == b0 && w.at( 1 ) == b1 && w.at( 2 ) == b2 && w.at( 3 ) == b3 && w.at( 4 ) == b4 && w.at( 5 ) == b5
         && w.at( 6 ) == b6 && w.at( 7 ) == b7 ) {
      return 1;
    }
    return 0;
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint8_t b0, b1, b2, b3, b4, b5, b6, b7;
};

}
