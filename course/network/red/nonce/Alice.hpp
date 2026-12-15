/*
  Lesson 12, red case (a): Alice uses each message as its own nonce. A nonce must never repeat, and
  no two messages of hers are the same, so it saves her keeping a count. But a nonce is not hidden by
  the cipher, however perfect: it is sent beside, or within, what is sealed. So the network reads
  every message as it goes by.
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Alice
{
public:
  Alice() noexcept
  {
    key = Strong::key();
  }

  Strong::Term act( const Strong::Term& given ) noexcept
  {
    /* (the fault: the secret is the nonce) */
    return Strong::seal( key, given, given );
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Term key;
};
