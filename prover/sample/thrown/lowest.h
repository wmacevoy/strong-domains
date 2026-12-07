/*
  prover sample: a call of a part's method that may throw (since 2026-12-07).

  Lowest has a Pile as a part: its least calls the part's, which may throw, and so declares the
  throw too. (Pile's claims, claims/Pile.claims.cpp, call least where a number was given: a call in a
  claim of what may throw owes that it gives.)
*/
#pragma once
#include <cstdint>
#include <stdexcept>
#include "../../trusted/throws.h"
#include "pile.h"

class Lowest
{
public:
  Lowest() noexcept : pile() {}

  void add( uint32_t x ) noexcept { pile.add( x ); }

  uint32_t least() const THROWS( std::logic_error ) { return pile.least(); }

  bool invariant() const { return true; }

private:
  Pile pile;
};
