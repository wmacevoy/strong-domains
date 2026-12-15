/*
  The course's network (lesson 12): one end of an exchange. Alice seals what her user gives her
  under the key she shares with Bob, and sends the nonce beside it, in the clear. Her nonces are
  even, 0, 2, 4, ...: Bob's are odd, so no nonce is ever used by both. She takes nothing from the
  network: what Bob sends back she ignores.

  She holds the key only as a handle of the cipher (Strong::Cipher): she can seal with it, and
  nothing else. Past her last even nonce she stops rather than wrap: a nonce used again under one
  key gives the key away.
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
    uint64_t nonce = 2 * count;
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
