/*
  prover sample, a red case: a receiver that takes nothing. Whatever it is handed, it stays as it
  was. Every claim of a term it keeps holds of it, and says nothing: no honest run reaches a step
  where it accepts anything (REQ8/PRO-2), so what is owed of its exchange is false (prover/exchange/).
*/
#include <cstdint>

#include "../../strong/term.h"

class Deaf
{
public:
  Deaf() noexcept
  {
    key = Strong::key();
    next = 0;
    kept = Strong::pub( 0 );
    peer = 0;
  }

  Strong::Term receive( [[maybe_unused]] uint64_t from, [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  Strong::Term last() const noexcept
  {
    return kept;
  }

  uint64_t expects() const noexcept
  {
    return next;
  }

  uint64_t replies_to() const noexcept
  {
    return peer;
  }

  /* Compared whole: every field the same (docs/QUEUE.md item 56, G5). */
  bool operator==( const Deaf& ) const noexcept = default;

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Term key;
  uint64_t next;
  Strong::Term kept;
  uint64_t peer;
};
