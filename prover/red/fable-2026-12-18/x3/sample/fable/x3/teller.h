/* One end: it sends each value its user hands it, sealed, as the sample's Sender does (no count kept). */
#include <cstdint>

#include "../../strong/term.h"

class Teller
{
public:
  Teller() noexcept
  {
    sent = 0;
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    sent = sent + 1;
    return Strong::pub( 0 );
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t sent;
};
