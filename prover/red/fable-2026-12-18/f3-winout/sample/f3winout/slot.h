/* A table of four bytes and the place of the one in use, kept below 4 by the invariant; `place`
   gives back a window of that one byte, which may be written. */
#include <cstdint>
#include <cstring>

#include "../../trusted/subarray.h"

class Slot
{
public:
  Slot() noexcept
  {
    memset( at, 0, sizeof( at ) );
    memset( table, 0, sizeof( table ) );
  }

  /* Where the place is kept, to be written. */
  Strong::subarray<unsigned char*> place() noexcept
  {
    const Strong::subarray<unsigned char*> w( at, 1 );
    return w;
  }

  /* The byte in use: safe by the invariant. */
  unsigned char get() const noexcept
  {
    return table[at[0]];
  }

  bool invariant() const
  {
    return at[0] < 4;
  }

private:
  unsigned char table[4];
  unsigned char at[1];
};
