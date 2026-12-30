/*
  prover sample: a value of a proved class lent for reading (`const T&`), and a number lent so
  (since 2026-12-13; docs/STRONG_DOMAINS.md, "The ABI is a borrow").

  pour says how many of `want` beans two jars can take between them, the first filled first. Each
  jar is lent for the call: pour reads it by its own const methods, as it would a copy, and keeps
  nothing of it; no bean count is copied out of a jar to be handed in. What is owed of pour is that it
  commits no memory error for every two jars that keep Jar's invariant, and every number; its claim
  (claims/pour.claims.cpp) says what it gives, of two jars a claim makes.
*/
#pragma once
#include <cstdint>

#include "set/jar.h"

inline uint32_t pour( const Jars::Jar& first, const Jars::Jar& second, const uint32_t& want ) noexcept
{
  uint32_t a = first.roomFor( want );
  uint32_t b = second.roomFor( want - a );
  return a + b;
}
