/*
  prover sample: a class that keeps, in a field of its own, the number a bounded one it is handed
  gives, as a consumer's counter keeps its top (2026-12-14; prover/FINDINGS.md, 2026-12-17). Latest's invariant is the bound of
  what it takes, and Latest sees bounded_of through its laws alone: so `take` keeps the invariant
  only because bounded_of claims of every instance that its number is within its bounds. Count is
  not Tank's instance (bounded<0, 100, uint32_t>), the one alone of which that was claimed before.
*/
#include "strong/bounded.h"
#include <cstdint>

namespace Strong {

static const uint64_t MOST = 4611686018427387903u; /* 2^62 - 1 */

typedef bounded<0, MOST, uint64_t> Count;

class Latest
{
private:
  uint64_t top;

public:
  Latest() noexcept : top( 0 ) {}

  void take( Count c ) noexcept { top = c.number(); }

  uint64_t at( void ) const noexcept { return top; }

  bool invariant() const { return top <= MOST; }
};

}
