/*
  prover sample: a write through a window (queue item 45, gap j; since 2026-12-13).

  A Piece is where some bytes belong in a whole: an offset and a length, which it keeps inside a
  whole of 1200 bytes (its invariant). place copies the piece's part of the bytes `from` (the first
  `length` of them) into the window `to`, lent for writing, at the piece's offset. Bytes from anyone
  are put where the proved Piece says, and nowhere else: what is owed of place is that it writes
  nothing outside `to` and reads nothing outside `from`, for every two windows, every Piece. The
  test that `to` holds a whole is all it needs: the invariant says the rest.
*/
#pragma once
#include <cstdint>

#include "strong/subarray.h"

class Piece
{
public:
  static const uint32_t WHOLE = 1200;

  Piece() noexcept
  {
    offset = 0;
    length = 0;
  }

  /* Where the piece is, if it lies inside a whole; it stays where it was if not. */
  bool move( uint32_t at, uint32_t n ) noexcept
  {
    if ( at > WHOLE ) return false;
    if ( n > WHOLE - at ) return false;
    offset = at;
    length = n;
    return true;
  }

  /* The piece's bytes, the first `length` of `from`, put into `to` at the piece's offset. */
  bool place( Strong::subarray<const unsigned char*> from, Strong::subarray<unsigned char*> to ) const noexcept
  {
    if ( to.size() < WHOLE ) return false;
    if ( from.size() < length ) return false;
    to.put( offset, from.sub( 0, length ) );
    return true;
  }

  bool invariant() const { return offset <= WHOLE && length <= WHOLE - offset; }

private:
  uint32_t offset;
  uint32_t length;
};
