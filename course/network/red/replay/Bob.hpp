/*
  Lesson 12, red case (b): Bob answers every message from Alice he can open, without asking whether
  he has had it before. His answer says nothing secret (how many he has heard), so answering twice
  seems harmless. Against a network that never hands a message on twice, it is: the proof passes
  (red/PostOffice.lean). Against the real one it is not: handed Alice's first message again, he seals
  a second, different answer under the nonce of his first, and two terms under one key and nonce give
  the network the key.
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
      /* (the fault: no "not behind": a message handed again is answered again) */
      if ( n % 2 == 0 && n < UINT64_MAX ) {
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
