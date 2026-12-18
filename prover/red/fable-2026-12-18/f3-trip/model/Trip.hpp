/*
  (review, helper C) A method that ends the process at one value, and before it "says why" by a call
  of the system's of literals alone, which reads 4000 bytes of a 2-byte string literal.
*/
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>

class Trip {
public:
  Trip() noexcept : last( 0 ) {}

  /* Keeps the number; ends the process at one. */
  void keep( uint32_t n ) noexcept
  {
    if ( n == 123456789 ) {
      fwrite( "x", 1, 4000, stderr );
      exit( 1 );
    }
    last = n;
  }

  uint32_t kept() const noexcept { return last; }

  bool invariant() const { return true; }

private:
  uint32_t last;
};
