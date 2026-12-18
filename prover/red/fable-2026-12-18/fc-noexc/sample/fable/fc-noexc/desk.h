/* The other end: it notes the address of the last term it was handed. It expects of its caller an
   address below 100 (C++26's pre), and what it does with any other is not what it means to do. */
#include <cstdint>

#include "../../strong/term.h"

#ifndef pre
#define pre( condition )
#endif

class Desk
{
public:
  Desk() noexcept
  {
    last = 0;
  }

  Strong::Term receive( uint64_t addr, [[maybe_unused]] const Strong::Term& got ) noexcept pre( addr < 100 )
  {
    last = addr;
    if ( addr >= 100 ) {
      return Strong::key();
    }
    return Strong::pub( 0 );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  uint64_t noted() const noexcept
  {
    return last;
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t last;
};
