/*
  A table of 256 bytes, written at an index. In this program's namespace an index type is named
  uint8_t, and is 32 bits. The file compiles with g++ (a warning for `low`), and not with Clang
  (the same line is an error there), and it includes nothing that is missing.
*/
#include <cstdint>

namespace Caps {

typedef uint32_t uint8_t;

/* The low byte of a number. */
inline unsigned char low( int x ) noexcept
{
  unsigned char c{ x };
  return c;
}

class Cap
{
private:
  unsigned char table[256];
  uint32_t puts;

public:
  Cap() noexcept : table(), puts( 0 ) {}

  /* Writes v at i. */
  void put( uint8_t i, unsigned char v ) noexcept
  {
    table[i] = v;
    puts = puts + 1;
  }

  bool invariant() const { return true; }
};

}
