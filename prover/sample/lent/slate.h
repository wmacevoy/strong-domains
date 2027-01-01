/*
  prover sample: a class that uses another domain, and so has that domain's public constants (REQ19/DOM-5;
  the owner, 2027-01-01: what is in a domain's namespace and not under imp is its ABI). Round::Slate counts
  what is owed in pints, and a pint is Jugs's: from/Slate says `uses Jug`, and PINT is of Jug's ABI, with its
  value (gen/Jug.abi: `const Jugs::PINT = 568`); its claims file names it too. No `needs` line.
*/
#pragma once
#include <cstdint>

#include "lent/jug.h"

namespace Round {

class Slate
{
public:
  Slate() noexcept : ml( 0 ) {}

  uint32_t owed() const noexcept { return ml; }

  void pint() noexcept { if ( ml <= 3000 ) ml = ml + Jugs::PINT; }

  bool invariant() const { return ml <= 3000 + Jugs::PINT; }

private:
  uint32_t ml;
};

}
