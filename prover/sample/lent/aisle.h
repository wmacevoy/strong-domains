/*
  prover sample: a class of the same domain that has a bay as a part: its state is of a keg's state
  too, since its bay's is (REQ19/DOM-5).
*/
#pragma once
#include <cstdint>

#include "lent/bay.h"

namespace Stock {

class Aisle
{
public:
  Aisle() noexcept : bay() {}

  uint32_t level() const noexcept { return bay.level(); }

  void refill() noexcept { bay.refill(); }

  bool invariant() const { return true; }

private:
  Bay bay;
};

}
