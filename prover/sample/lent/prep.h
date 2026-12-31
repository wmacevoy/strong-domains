/*
  prover sample: a proved user, at a class, of what is written over a vocabulary (REQ19/DOM-5, point 5).
  Cook::prep readies the vat it is lent. Prime::ready is proved once, for every S that keeps
  Flow::Source's laws; prep has that of a vat only because Vats::Vat is shown to fit
  (from/Vat_fits_Source, which from/prep names).
*/
#pragma once
#include <cstdint>

#include "lent/vat.h"
#include "lent/ready.h"

namespace Cook {

inline void prep( Vats::Vat& vat ) noexcept
{
  Prime::ready( vat );
}

}
