/*
  prover sample: a VOCABULARY (REQ19/DOM-5, point 5). Flow::Source is a set of laws with no code: the
  words anything a pull's water is drawn from answers to, and what is claimed of them
  (claims/Source.claims.cpp). Nothing here runs. A domain may be written over any S that keeps
  these laws (ready.h), and a class fits by a proof that its own laws give these (from/Keg_fits_Source,
  from/Vat_fits_Source).
*/
#pragma once
#include <cstdint>

namespace Flow {

class Source {
public:
  // How much it holds, in ml.
  uint32_t level() const noexcept;
  // Filled, as full as it gets.
  void fill() noexcept;

private:
  // Never written: no code can make a Source. It is a set of laws, and each class that fits is a real one.
  Source();
};

}
