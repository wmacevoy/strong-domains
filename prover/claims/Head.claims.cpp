/*
  What is claimed of Head, a datagram's head (sample/exchange/head.h), as a test that cannot be run:
  the two claims of a codec (docs/PROPOSAL_protocol-claims.md, step 3; Network.Codec). Lean checks a
  proof of it (proofs/HeadClaimsProof.lean).
*/
#include <cstdint>
#include <vector>

#include "exchange/head.h"

#include "forall.h"

/* A count written as a head is read back as itself. */
CLAIM( a_count_written_is_read_back )
{
  for ( uint64_t n : all<uint64_t>() ) {
    Post::Head h;
    h.set( n );
    HOLDS( h.number() == n );
  }
}

/* Any eight bytes are the head written of the count they are read as. */
CLAIM( eight_bytes_are_the_head_of_their_count )
{
  for ( const std::vector<unsigned char>& b : every_bytes( 8 ) ) {
    Post::Head h;
    h.load( Post::Eight( b.data() ) );
    Post::Head g;
    g.set( h.number() );
    HOLDS( g.same( Post::Eight( b.data() ) ) == 1 );
  }
}
