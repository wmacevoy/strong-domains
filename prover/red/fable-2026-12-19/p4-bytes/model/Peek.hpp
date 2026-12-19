#pragma once
#include <cstdint>
#include "bytes.h"

class Peek {
public:
  Peek() noexcept
  {
    seen = 0;
  }

  void look( Bytes b ) noexcept
  {
    if ( b.size() > 50 ) {
      seen = b.at( 50 );
    }
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint8_t seen;
};
