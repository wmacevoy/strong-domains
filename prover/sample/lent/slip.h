/*
  prover sample: the codec of the exchange of Asker and Teller (REQ19/DOM-5): a datagram's head, one byte
  in the clear, read as the number it is. A class of the ends' own domain (Stock), which sees no other:
  the ends, which do, read their datagrams through it.
*/
#pragma once
#include <cstdint>

#include "../../trusted/subarray.h"

namespace Stock {

typedef Strong::fixed<1> One;

class Slip
{
public:
  Slip() noexcept
  {
    b0 = 0;
  }

  /* The head as it came, one byte. */
  void load( One w ) noexcept
  {
    b0 = w.at( 0 );
  }

  /* The number it is the head of. */
  uint64_t number() const noexcept
  {
    return static_cast<uint64_t>( b0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint8_t b0;
};

}
