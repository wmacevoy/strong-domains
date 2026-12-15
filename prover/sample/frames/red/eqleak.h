/* review red case: the sender of ../sender.h, but its nonce in the clear says whether its user's value
   equals the one before (2*count + 1 if so), told by opens() alone, a sound operation. */
#include <cstdint>

#include "../../strong/term.h"

class FramedEq
{
public:
  FramedEq() noexcept
  {
    count = 0;
    last = Strong::pub( 0 );
  }

  Strong::Term act_gives( const Strong::Term& given ) const noexcept
  {
    if ( count >= UINT64_MAX / 4 ) {
      return Strong::pub( 0 );
    }
    uint64_t same = 0;
    if ( Strong::opens( given, Strong::pub( 0 ), Strong::seal( last, Strong::pub( 0 ), Strong::pub( 0 ) ) ) ) {
      same = 1;
    }
    return Strong::pair( Strong::pub( count * 2 + same ), Strong::pair( Strong::pub( count ), Strong::pair( Strong::pub( 1 ), given ) ) );
  }

  void act( const Strong::Term& given ) noexcept
  {
    if ( count < UINT64_MAX / 4 ) {
      count = count + 1;
      last = given;
    }
  }

  Strong::Term receive_gives( [[maybe_unused]] const Strong::Term& got ) const noexcept
  {
    return Strong::pub( 0 );
  }

  void receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t count;
  Strong::Term last;
};
