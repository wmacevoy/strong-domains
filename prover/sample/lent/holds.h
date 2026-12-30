/*
  prover sample: a value of another domain lent to read, by a function that states laws (REQ19/DOM-5,
  points 1 to 3). Sight::holds is lent a keg (const Kegs::Keg&) and says whether it holds so much.
  Its laws (claims/holds.claims.cpp) speak of the keg in Kegs's own word, level, and are kept for
  every state of a keg that keeps Kegs's laws: nothing of how a keg is written is known here.
*/
#pragma once
#include <cstdint>

#include "lent/keg.h"

namespace Sight {

inline bool holds( const Kegs::Keg& keg, uint32_t ml ) noexcept
{
  return ml <= keg.level();
}

}
