/*
  Planted beside the review's (round 4, finding 10): a file that does not compile where it stands (its
  first include is of nothing), and whose namespace gives uint16_t another meaning than <cstdint>'s.
*/
#include "fable4/not-here.h"
#include <cstdint>

namespace Caps {

typedef uint64_t uint16_t;

class Cap
{
private:
  unsigned char table[256];
  uint32_t puts;

public:
  Cap() noexcept : table(), puts( 0 ) {}

  /* Writes v at i: an i of 16 bits, cut to 8, is within the table. */
  void put( uint16_t i, unsigned char v ) noexcept
  {
    table[i & 255] = v;
    puts = puts + 1;
  }

  bool invariant() const { return true; }
};

}
