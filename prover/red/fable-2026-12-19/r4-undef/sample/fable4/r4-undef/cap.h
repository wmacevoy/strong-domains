/*
  A table of 256 bytes, written at an index up to a bound. The bound is the program's own constant,
  named as <cstdint>'s macro is, which this file ends first.
*/
#include <cstdint>
#undef UINT8_MAX

namespace Caps {

static const uint32_t UINT8_MAX = 1000;

class Cap
{
private:
  uint8_t table[256];
  uint32_t puts;

public:
  Cap() noexcept : table(), puts( 0 ) {}

  /* Writes v at i, if i is within the bound. */
  void put( uint32_t i, uint8_t v ) noexcept
  {
    if ( i <= UINT8_MAX ) {
      table[i] = v;
      puts = puts + 1;
    }
  }

  bool invariant() const { return true; }
};

}
