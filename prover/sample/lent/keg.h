/*
  prover sample: a keg of at most 2000 ml, the value the other samples of this folder are lent
  (REQ19/DOM-5: another domain's value is opaque, wherever it stands). What is drawn must be
  there: draw says so (pre), and its caller shows it.
*/
#pragma once
#include <cstdint>

#ifndef pre
#define pre( condition )
#endif

namespace Kegs {

class Keg
{
public:
  static const uint32_t FULL = 2000;

  Keg() noexcept : ml( FULL ) {}

  uint32_t level() const noexcept { return ml; }

  /* n ml drawn: they must be there. */
  void draw( uint32_t n ) pre( n <= level() ) { ml = ml - n; }

  void fill() noexcept { ml = FULL; }

  /* It never holds more than 2000 ml. */
  bool invariant() const { return ml <= FULL; }

private:
  uint32_t ml;
};

}
