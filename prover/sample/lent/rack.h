/*
  prover sample: a class with laws whose state is over another domain's (REQ19/DOM-5). Stock::Rack has a
  keg, of the domain Kegs, and states laws: a domain outside Stock uses it through them (depot.h), and
  where the real thing runs, the comparison, a rack is its model over a keg's.
*/
#pragma once
#include <cstdint>

#include "lent/keg.h"

namespace Stock {

class Rack
{
public:
  Rack() noexcept : keg(), taken( 0 ) {}

  uint32_t level() const noexcept { return keg.level(); }

  void refill() noexcept { keg.fill(); if ( taken < 1000 ) taken = taken + 1; }

  bool invariant() const { return taken <= 1000; }

private:
  Kegs::Keg keg;
  uint32_t taken;
};

}
