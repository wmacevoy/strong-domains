/*
  Planted beside the review's reader-5 (QUEUE item 92): a number from outside, at least 1, indexes a
  bin of four by its top 3 bits: within it only while the number is below 2^63.
*/
#include <cstdint>

/* Any number from 1 up to most. Not read: its contract is in from/Bin. */
uint64_t fetch( uint64_t most );

class Bin
{
private:
  unsigned char room[4];

public:
  Bin() noexcept : room() {}

  unsigned char look( uint64_t most ) noexcept
  {
    uint64_t got = fetch( most );
    return room[ got >> 61 ];
  }
};
