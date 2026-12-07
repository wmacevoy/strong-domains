/*
  prover sample: a collection, a line of tickets in a fixed array, whose invariant is a loop over
  neighbours: each ticket held is less than the next. The prover reads the loop as `Prooc.Sorted`
  and gives the model the array's view (a List) and the bridge, that the loop's neighbours in
  order are the view `Pairwise` in order; the proof says each law of the view. The loop needs the
  guard before it, that the count fits the array: without it, it could read outside.
*/
#pragma once
#include <cstdint>

class Line
{
public:
  static const uint32_t MOST = 64;

  Line() noexcept : ticket(), count( 0 ) {}

  uint32_t size() const noexcept { return count; }

  /* The ticket at a place in line, the first at 0 (0 past the end). */
  uint32_t at( uint32_t place ) const noexcept
  {
    if ( place >= count ) return 0;
    return ticket[place];
  }

  /* A ticket put at the end of the line, if there is room and it is greater than the last. */
  bool add( uint32_t t ) noexcept
  {
    if ( count >= MOST ) return false;
    if ( count > 0 && t <= ticket[count - 1] ) return false;
    ticket[count] = t;
    count = count + 1;
    return true;
  }

  /* The first in line, served and taken off it (0 if there is none). */
  uint32_t serve() noexcept
  {
    if ( count == 0 ) return 0;
    uint32_t first = ticket[0];
    for ( uint32_t i = 1; i < count; i++ ) {
      ticket[i - 1] = ticket[i];
    }
    count = count - 1;
    return first;
  }

  /* At most 64, and each ticket held is less than the next held. */
  bool invariant() const
  {
    if ( !( count <= MOST ) ) return false;
    for ( uint32_t i = 1; i < count; i++ )
      if ( !( ticket[i - 1] < ticket[i] ) ) return false;
    return true;
  }

private:
  uint32_t ticket[MOST];
  uint32_t count;
};
