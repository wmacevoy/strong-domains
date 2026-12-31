/*
  prover sample: a function seen by its model that sees another domain only as a local (REQ19/DOM-5).
  Stock::imp::spare makes a keg, of the domain Kegs, fills it and says what it holds: no state of
  Stock's is over a keg's here, yet each definition of its model is given a state of a keg. Stock::spare
  calls it, as a member of its own domain: its model hands that state on by name (`uses Keg` too).
*/
#pragma once
#include <cstdint>

#include "lent/keg.h"

namespace Stock {

namespace imp {

inline uint32_t spare() noexcept
{
  Kegs::Keg keg;
  keg.fill();
  return keg.level();
}

}

inline uint32_t spare() noexcept { return imp::spare(); }

}
