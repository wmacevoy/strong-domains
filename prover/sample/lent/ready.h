/*
  prover sample: a domain written over a set of laws (REQ19/DOM-5, point 5). Prime::ready makes a
  source ready for a pull: filled, if it holds less than one. It is written over any S that keeps the
  laws of the vocabulary Flow::Source, and names no class (from/ready: `over S Source`). It is proved
  once, of those laws alone, and so of a keg, a vat, and whatever fits later.
*/
#pragma once
#include <cstdint>

#include "lent/source.h"

namespace Prime {

template <class S>
inline void ready( S& source ) noexcept
{
  if ( source.level() < 250 ) source.fill();
}

}
