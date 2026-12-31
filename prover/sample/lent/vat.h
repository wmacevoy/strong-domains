/*
  prover sample: a vat of 5000 ml, written with no knowledge of Flow::Source. It fits that
  vocabulary by a proof from its own laws (from/Vat_fits_Source; REQ19/DOM-5, point 5).
*/
#pragma once
#include <cstdint>

namespace Vats {

class Vat {
public:
  static const uint32_t FULL = 5000;

  Vat() noexcept : ml( 0 ) {}

  uint32_t level() const noexcept { return ml; }

  void fill() noexcept { ml = FULL; }

  /* A glass of 200 ml drawn, if it is there. */
  void glass() noexcept { if ( ml >= 200 ) ml = ml - 200; }

  /* It never holds more than 5000 ml. */
  bool invariant() const { return ml <= FULL; }

private:
  uint32_t ml;
};

}
