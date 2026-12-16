/*
  Lesson 12, red case (a): Alice uses one nonce for every message. A count of her nonces is one more
  thing to keep, and the nonce is sent in the clear anyway, so why not always 0? Because two different
  messages sealed under one key with one nonce give the key away, however perfect the cipher: the
  network sees both go by, and then it has the key, and every secret sealed under it.
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Alice
{
public:
  Alice() noexcept
  {
    cipher = Strong::Cipher();
    count = 0;
  }

  /* Her user hands her something to send: it goes out sealed, under the nonce 2 * count. */
  Strong::Term act( const Strong::Term& given ) noexcept
  {
    if ( count >= 9223372036854775807u ) {
      return Strong::pub( 0 );
    }
    /* (the fault: the nonce is always 0) */
    uint64_t nonce = 0;
    Strong::Term body = given;
    cipher.seal( nonce, body );
    count = count + 1;
    return Strong::pair( Strong::pub( nonce ), body );
  }

  /* The network hands her a term: she ignores it, and sends nothing. */
  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t count;
};
