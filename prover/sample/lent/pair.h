/*
  prover sample: a proved user of a function that changes what it is lent (REQ19/DOM-5, point 4).
  Shift::pair lends the keg it is lent on to Tap::pull, twice, each call a statement of its own. It
  knows of the keg after each only what Tap's laws say of it, in Kegs's words.
*/
#pragma once
#include <cstdint>

#include "lent/keg.h"
#include "lent/pull.h"

namespace Shift {

inline void pair( Kegs::Keg& keg ) noexcept
{
  Tap::pull( keg );
  Tap::pull( keg );
}

}
