/*
  DRAFT for the owner's review (issue #7, step 2): what Mark promises, as its users see it. Not yet
  proved; not in claims/ until reviewed.
*/
#include <cstdint>

#include "made/mark.h"

#include "forall.h"

/* Of every Mark: its first 4 bytes are 0, and every byte past its 12th reads as 0. */
CLAIM( a_mark_begins_with_four_zeros )
{
  for ( Mark m : all<Mark>() ) {
    HOLDS( m.at( 0 ) == 0 && m.at( 1 ) == 0 && m.at( 2 ) == 0 && m.at( 3 ) == 0 );
  }
}

CLAIM( past_the_end_is_zero )
{
  for ( uint64_t i : all<uint64_t>() ) {
    for ( Mark m : all<Mark>() ) {
      HOLDS( i < 12 || m.at( i ) == 0 );
    }
  }
}

/* Every byte is a byte. */
CLAIM( each_is_a_byte )
{
  for ( uint64_t i : all<uint64_t>() ) {
    for ( Mark m : all<Mark>() ) {
      HOLDS( m.at( i ) <= 255 );
    }
  }
}

/* Made of a number of one byte, its last byte is that number. (Of any number, its lowest byte: not
   said, since the claims language reads no arithmetic.) */
CLAIM( a_byte_is_its_last_byte )
{
  for ( uint32_t b : all<uint32_t>( 0, 255 ) ) {
    Mark m( b );
    HOLDS( m.at( 11 ) == b );
  }
}

/* NEW (arithmetic, the owner, 2026-12-14): made of any number, its last byte is that number's
   lowest byte. */
CLAIM( a_number_is_its_last_byte )
{
  for ( uint32_t b : all<uint32_t>() ) {
    Mark m( b );
    HOLDS( m.at( 11 ) == ( b & 255 ) );
  }
}
