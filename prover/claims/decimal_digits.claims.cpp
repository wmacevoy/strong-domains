/*
  Its laws' claims (issue #7, step 2; approved by the owner, 2026-12-14): what decimal_digits promises, as append_number
  sees it.
*/
#include <cstdint>

#include "borrow/append.h"

#include "forall.h"

/* A number has from 1 to 10 decimal digits. */
CLAIM( one_to_ten_digits )
{
  for ( uint32_t n : all<uint32_t>() ) {
    HOLDS( decimal_digits( n ) >= 1 && decimal_digits( n ) <= 10 );
  }
}

/* Below 10, one digit. */
CLAIM( below_ten_is_one_digit )
{
  for ( uint32_t n : all<uint32_t>( 0, 9 ) ) {
    HOLDS( decimal_digits( n ) == 1 );
  }
}
