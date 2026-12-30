#include <cstdint>

#include "stale/Slot.hpp"
#include "forall.h"

/* A new slot reads zero. */
CLAIM( a_new_slot_reads_zero )
{
  Stale::Slot slot;
  HOLDS( slot.read() == 0 );
}
