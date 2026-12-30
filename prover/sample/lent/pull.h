/*
  prover sample: a value of another domain lent to change (REQ19/DOM-5, point 4). Tap::pull is lent
  a keg (Kegs::Keg&) and draws 250 ml from it, if it is there; it says whether it was. The keg is
  changed only by Kegs's own ABI (draw), each call a statement of its own, so it comes back a keg
  that keeps Kegs's rule, by Kegs's laws (pull owes one statement, call_lent_keg).
*/
#pragma once
#include <cstdint>

#include "lent/keg.h"

namespace Tap {

inline bool pull( Kegs::Keg& keg ) noexcept
{
  if ( keg.level() < 250 ) return false;
  keg.draw( 250 );
  return true;
}

}
