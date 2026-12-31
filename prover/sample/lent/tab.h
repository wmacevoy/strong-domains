/*
  prover sample: a class written with a constant of another domain's header (REQ19/DOM-5). Round::Tab
  counts what is owed in pints, and a pint is Jugs's (`needs lent/jug.h PINT`): it uses nothing else of
  Jugs, and its claims file names that constant and nothing else of that header.
*/
#pragma once
#include <cstdint>

#include "lent/jug.h"

namespace Round {

class Tab
{
public:
  Tab() noexcept : ml( 0 ) {}

  uint32_t owed() const noexcept { return ml; }

  void pint() noexcept { if ( ml <= 5000 ) ml = ml + Jugs::PINT; }

  bool invariant() const { return ml <= 5000 + Jugs::PINT; }

private:
  uint32_t ml;
};

}
