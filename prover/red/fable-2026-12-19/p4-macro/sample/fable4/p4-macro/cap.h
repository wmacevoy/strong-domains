/*
  A table of 256 bytes, written at an index up to a bound. The bound is the program's own constant,
  named as a macro of <cstdint> is, a header this file does not include (planted beside the review's: SIZE_MAX).
*/

namespace Caps {

static const unsigned SIZE_MAX = 1000;

class Cap
{
private:
  unsigned char table[256];
  unsigned puts;

public:
  Cap() noexcept : table(), puts( 0 ) {}

  /* Writes v at i, if i is within the bound. */
  void put( unsigned i, unsigned char v ) noexcept
  {
    if ( i <= SIZE_MAX ) {
      table[i] = v;
      puts = puts + 1;
    }
  }

  bool invariant() const { return true; }
};

}
