/*
  prover sample: a jug of at most a pint, and the pint: a public constant of the domain Jugs, which a
  class of another domain may be written with (`needs lent/jug.h PINT`): its value is its meaning,
  and no law is owed of it.
*/
#pragma once
#include <cstdint>

namespace Jugs {

static const uint32_t PINT = 568;

static const uint32_t SPILL = 3;

class Jug
{
public:
  Jug() noexcept : ml( 0 ) {}

  uint32_t level() const noexcept { return ml; }

  void fill() noexcept { ml = PINT; }

  bool invariant() const { return ml <= PINT; }

private:
  uint32_t ml;
};

}
