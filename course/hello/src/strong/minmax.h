/*
  MinMax: the least and the greatest of the numbers it has been given. Its rule: until it has been
  given a number it holds none, and after, the least is at most the greatest.

  One ABI, for every caller. Asked for the least or the greatest before any number is given, it
  throws NoDataException, and says so in its declaration (THROWS, throws.h). The test is here, once:
  code that is not proved catches the throw, and code that is proved is shown never to cause it.
*/
#pragma once
#include <cstdint>
#include <exception>

#include "throws.h"

namespace Strong {

/* Thrown by MinMax's least and greatest when no number has been given. */
class NoDataException : public std::exception
{
public:
  NoDataException() noexcept {}
  const char *what() const noexcept override { return "no number has been given"; }
};

class MinMax
{
public:
  MinMax() noexcept : given( false ), lo( 0 ), hi( 0 ) {}

  /* Already given one number. */
  explicit MinMax( uint32_t first ) noexcept : given( true ), lo( first ), hi( first ) {}

  void add( uint32_t x ) noexcept
  {
    if ( !given || x < lo ) lo = x;
    if ( !given || x > hi ) hi = x;
    given = true;
  }

  bool any() const noexcept { return given; }

  uint32_t least() const THROWS( NoDataException )
  {
    if ( !given ) throw NoDataException();
    return lo;
  }

  uint32_t greatest() const THROWS( NoDataException )
  {
    if ( !given ) throw NoDataException();
    return hi;
  }

  /* Before any number, both are 0; after, the least is at most the greatest. */
  bool invariant() const { return ( given && lo <= hi ) || ( !given && lo == 0 && hi == 0 ); }

private:
  bool given;
  uint32_t lo;
  uint32_t hi;
};

}
