/* A shelf of slots; its size is chosen by RING_WIDE, which a build may set (-DRING_WIDE=0), else wide. */
#include <cstdint>

#ifndef RING_WIDE
#define RING_WIDE 1
#endif
#if RING_WIDE
#include "big.h"
#else
#include "small.h"
#endif

class Shelf2
{
private:
  uint32_t slots[ROOM];
  uint32_t last;

public:
  Shelf2() noexcept : slots(), last( 0 ) {}

  void put( uint32_t i ) noexcept
  {
    slots[i % 32] = 1;
    last = i % 32;
  }

  bool invariant() const { return last < 32; }
};
