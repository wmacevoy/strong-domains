/*
  prover sample: a class that has the two ends of an exchange as parts (sample/frames/sender.h and
  receiver.h, ends of terms), and takes their steps itself. What its user gives it, it hands the
  sender's step; what that step gives back to be sent, it hands the receiver's step, as from HERE.
  Nothing outside the porter reaches either end: each is a private part, made in the constructor,
  given out by no method, so its steps are taken here and nowhere else.

  So what is true of an end only because of who takes its steps is said here, as the porter's
  invariant, and proved of the porter's own methods: the receiver replies to no one, or to HERE.
  The receiver alone cannot say it (it is handed any address), and a program in which anything else
  could take its step could not either.
*/
#pragma once
#include <cstdint>

#include "../strong/term.h"
#include "frames/sender.h"
#include "frames/receiver.h"

namespace Framed {

class Porter
{
public:
  static const uint64_t HERE = 7;       /* the address the porter hands the receiver what was sent from */

  Porter() noexcept : sender(), receiver(), carried( 0 ) {}

  /* One value carried from the one end to the other: the sender's step taken of what was given,
     and the receiver's step taken of what the sender's gave back. */
  void carry( const Strong::Term& given ) noexcept
  {
    Strong::Term sent = sender.act_gives( given );
    sender.act( given );
    receiver.receive( HERE, sent );
    if ( carried < UINT64_MAX ) {
      carried = carried + 1;
    }
  }

  /* How many were carried (it stops at its last value), the least count the receiver takes next, and
     what the receiver kept last: a value, as the receiver gives it. */
  uint64_t count() const noexcept { return carried; }

  uint64_t expects() const noexcept { return receiver.expects(); }

  Strong::Term last() const noexcept
  {
    Strong::Term kept = receiver.last();
    return kept;
  }

  bool invariant() const { return receiver.replies_to() == 0 || receiver.replies_to() == HERE; }

private:
  FramedSender sender;
  FramedReceiver receiver;
  uint64_t carried;
};

}
