/*
  prover sample: a class of another domain that has a rack as a part, and knows of it only Stock's laws
  (REQ19/DOM-5): its state is of a rack's state, whatever that one's own state is over. It says `uses
  Keg` too, as the text it is read with names Kegs (rack.h).
*/
#pragma once
#include <cstdint>

#include "lent/rack.h"

namespace Yard {

class Depot
{
public:
  Depot() noexcept : rack(), visits( 0 ) {}

  uint32_t level() const noexcept { return rack.level(); }

  void visit() noexcept { rack.refill(); if ( visits < 1000 ) visits = visits + 1; }

  bool invariant() const { return visits <= 1000; }

private:
  Stock::Rack rack;
  uint32_t visits;
};

}
