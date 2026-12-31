/*
  prover sample: a class that has another domain's value as a part (REQ19/DOM-5). Stock::Bay has a
  keg, of the domain Kegs, and knows of it only Kegs's laws: its state is of a keg's state.
*/
#pragma once
#include <cstdint>

#include "lent/keg.h"

namespace Stock {

class Bay
{
public:
  Bay() noexcept : keg(), taken( 0 ) {}

  uint32_t level() const noexcept { return keg.level(); }

  void refill() noexcept { keg.fill(); if ( taken < 1000 ) taken = taken + 1; }

  bool invariant() const { return taken <= 1000; }

private:
  Kegs::Keg keg;
  uint32_t taken;
};

}
