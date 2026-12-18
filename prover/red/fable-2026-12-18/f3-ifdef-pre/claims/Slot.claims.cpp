#include <cstdint>

#include "fable/f3-ifdef-pre/slot.h"
#include "forall.h"

/* A cell never set reads 0, and so does a place that is no cell. */
CLAIM( a_cell_never_set_reads_zero )
{
  for ( uint32_t i : all<uint32_t>() ) {
    Slot slot;
    HOLDS( slot.get( i ) == 0 );
  }
}

/* A put anywhere ends with no memory error (a call in a claim says so), and writes no place that is no cell. */
CLAIM( any_put_is_safe )
{
  for ( uint32_t i : all<uint32_t>() ) {
    for ( uint8_t v : all<uint8_t>() ) {
      Slot slot;
      slot.put( i, v );
      HOLDS( slot.get( 4 ) == 0 );
    }
  }
}
