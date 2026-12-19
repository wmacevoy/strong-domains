/*
  A value kept whole. `word` is the widest unsigned type the compiler at hand is known to do well.
*/
#pragma once
#include <cstdint>
#ifdef NARROW_WORD
typedef uint32_t word;
#else
typedef uint64_t word;
#endif
#undef NARROW_WORD
#define NARROW_WORD

class Wide {
public:
  Wide() noexcept
  {
    kept = 0;
  }

  /* Keeps v if it is of the band 305419896 (its high half), and nothing otherwise. */
  void keep(uint64_t v) noexcept
  {
    uint64_t half = 32;
    kept = 0;
    if (v >> half == 305419896) kept = v;
  }

  uint64_t get() const noexcept
  {
    return kept;
  }

  bool invariant() const
  {
    return true;
  }

private:
  word kept;
};
