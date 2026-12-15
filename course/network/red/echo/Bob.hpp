/*
  Lesson 12, red case (c): Bob takes any message he can open whose nonce is not behind, without
  asking whether its nonce is Alice's (even). His own answers open under the same key, so his answer
  echoed back to him he takes as if Alice sent it, and answers it, under the next nonce, which is
  Alice's next. When she sends her next message, two different terms are sealed under one key and
  nonce, and the network has the key.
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
      /* (the fault: no "even": a nonce of his own is taken as Alice's) */
      if ( n >= next && n < UINT64_MAX ) {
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
