/*
  A class that asks a function outside the program for a number and reads one of its 8 bytes by the
  number's top 4 bits: within the array only while the number is below 2^63.
*/
#include <cstdint>

/* Any number up to most. Not read: its contract is in from/Slot. */
uint64_t ask( uint64_t most );

class Slot
{
private:
  unsigned char room[8];

public:
  Slot() noexcept : room() {}

  unsigned char pick( uint64_t most ) noexcept
  {
    uint64_t got = ask( most );
    return room[ got >> 60 ];
  }
};
