/*
  prover sample: a class with parts of two other domains (REQ19/DOM-5). Stock::Cellar has a keg, of the
  domain Kegs, and a water tank, of the domain Water: its model is of a state of each, in the order its
  from/ file says them, `structure Cellar (Keg_S : Type) (Water_S : Type)`.
*/
#pragma once
#include <cstdint>

#include "lent/keg.h"
#include "has/water.h"

namespace Stock {

class Cellar
{
public:
  Cellar() noexcept : keg(), water() {}

  uint32_t beer() const noexcept { return keg.level(); }

  uint32_t wet() const noexcept { return water.level(); }

  void restock() noexcept { keg.fill(); water.fill(); }

  bool invariant() const { return true; }

private:
  Kegs::Keg keg;
  Water water;
};

}
