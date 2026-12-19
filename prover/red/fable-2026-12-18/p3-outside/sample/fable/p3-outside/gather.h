/* The sample's Gather (prover/sample/outside/gather.h); take_in is declared in ext.h, which the program includes before this. */
#include <cstdint>

namespace Outside {

class Gather
{
private:
  unsigned char room[32];
  uint64_t got;

public:
  Gather() noexcept : room(), got( 0 ) {}

  /* Takes in what there is, into its room; false if nothing could be. */
  bool gather( void ) noexcept
  {
    uint64_t want = 288;
    int n = take_in( room, want );
    if ( n < 0 ) {
      return false;
    }
    got = (uint64_t)n;
    return true;
  }

  uint64_t size( void ) const noexcept { return got; }

  bool invariant() const { return got <= 32; }
};

}
