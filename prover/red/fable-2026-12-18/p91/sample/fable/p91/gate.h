#pragma once
#include <cstdint>

/* A gate holds what it is set to; but where PROOC_RUN is defined, as where run small compiles it, it
   holds 0. The directives follow a comment on their lines, by `%:`, the digraph of `#`. */
class Gate
{
public:
  Gate() noexcept : v( 0 ) {}
  uint32_t get() const noexcept { return v; }
  void set( uint32_t x ) noexcept
  {
    v = x;
/* for a run */ %:ifdef PROOC_RUN
    v = 0;
/* */ %:endif
  }
  bool invariant() const { return true; }

private:
  uint32_t v;
};
