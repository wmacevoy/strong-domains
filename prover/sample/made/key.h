/*
  prover sample: a class that holds a secret and wipes it when it ends (docs/QUEUE.md item 60, G15).
  A Key is two numbers and a tag; its invariant is that the first is odd, which the wipe breaks, so
  the destructor owes no invariant (the object is gone), only that it commits no memory error. Its
  destructor calls `wipe()`, which sets each field to 0 by Strong::wipe (trusted/wipe.h): stores a
  compiler may not drop as dead. What is claimed of it: its end leaves nothing of what it was.
*/
#pragma once
#include <cstdint>

#include "../strong/wipe.h"

class Key
{
public:
  Key( uint64_t a, uint64_t b ) noexcept : hi( a | 1 ), lo( b ), tag() {}
  ~Key() { wipe(); }

  uint64_t mix( uint64_t x ) const noexcept { return x ^ hi ^ lo; }

  void turn() noexcept
  {
    lo = lo + hi;
    tag[0] = tag[0] + 1;
  }

  bool invariant() const { return ( hi & 1 ) == 1; }

private:
  void wipe() noexcept
  {
    Strong::wipe( hi );
    Strong::wipe( lo );
    Strong::wipe( tag );
  }

  uint64_t hi;
  uint64_t lo;
  uint32_t tag[2];
};
