/*
  prover sample: a user of a domain that is lent another's value (REQ19/DOM-5, point 3). Bar::serves
  lends the keg it is lent on to Sight::holds, and is proved from Sight's laws and Kegs's, for every
  keg and every sight that keep them: never from either model.
*/
#pragma once
#include <cstdint>

#include "lent/keg.h"
#include "lent/holds.h"

namespace Bar {

inline uint32_t serves( const Kegs::Keg& keg ) noexcept
{
  if ( Sight::holds( keg, 500 ) ) return 2;
  if ( Sight::holds( keg, 250 ) ) return 1;
  return 0;
}

}
