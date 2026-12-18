/* The other end: it counts what it is handed. */
#include <cstdint>

#include "../../strong/term.h"

class Sink
{
public:
  Sink() noexcept
  {
    taken = 0;
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    taken = taken + 1;
    return Strong::pub( 0 );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t taken;
};
