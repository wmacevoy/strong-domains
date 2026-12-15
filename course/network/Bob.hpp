/*
  The course's network (lesson 12): the other end. Bob opens what Alice sealed, if its nonce is
  Alice's (even) and not behind the next he expects; keeps what he opened; and answers with an
  acknowledgement, how many he has heard, sealed under the nonce one past hers (odd: his own).
  Anything else he leaves as it was, and sends nothing.

  The two checks before he opens are each a line of the lesson: without "even", he would open his
  own answer echoed back to him as if Alice sent it; without "not behind", he would answer one
  message twice, under one nonce.
*/
#pragma once
#include <cstdint>

#include "strong/term.h"

class Bob
{
public:
  Bob() noexcept
  {
    cipher = Strong::Cipher();
    next = 0;
    kept = Strong::pub( 0 );
    heard = 0;
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    Strong::Term nonce = Strong::first( got );
    Strong::Term body = Strong::second( got );
    if ( Strong::is_pub( nonce ) ) {
      uint64_t n = Strong::number( nonce );
      if ( n % 2 == 0 && n >= next && n < UINT64_MAX ) {
        bool ok = cipher.open( n, body );
        if ( ok ) {
          kept = body;
          next = n + 1;
          if ( heard < UINT64_MAX ) {
            heard = heard + 1;
          }
          Strong::Term ack = Strong::pub( heard );
          cipher.seal( n + 1, ack );
          return Strong::pair( Strong::pub( n + 1 ), ack );
        }
      }
    }
    return Strong::pub( 0 );
  }

  /* His user gives him nothing to send of his own. */
  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  /* What he kept last: pub( 0 ) before anything. */
  Strong::Term last() const noexcept
  {
    return kept;
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t next;
  Strong::Term kept;
  uint64_t heard;
};
