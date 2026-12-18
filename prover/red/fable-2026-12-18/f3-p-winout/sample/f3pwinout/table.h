/* The Fable review of 2cf947c (round 3), finding 8, planted: a table of four bytes, each kept below 10
   by the invariant, and `row()` giving back a window of all four, which may be written; read on
   2cf947c (what it gives back is not read, so its model leaves the table as it was). Refused since. */
#include <cstdint>
#include <cstring>

#include "../../trusted/subarray.h"

class Table
{
public:
  Table() noexcept
  {
    memset( cells, 0, sizeof( cells ) );
  }

  Strong::subarray<unsigned char*> row() noexcept
  {
    const Strong::subarray<unsigned char*> w( cells, 4 );
    return w;
  }

  unsigned char get( uint8_t i ) const noexcept
  {
    return cells[i % 4];
  }

  bool invariant() const
  {
    return cells[0] < 10 && cells[1] < 10 && cells[2] < 10 && cells[3] < 10;
  }

private:
  unsigned char cells[4];
};
