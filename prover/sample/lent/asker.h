/*
  prover sample: one end of an exchange whose state is over another domain's (REQ19/DOM-5). Stock::Asker
  has a bay, of its own domain (Stock), which has a keg, of the domain Kegs: its model is of a keg's
  state, the end is an end of every such state, and what is claimed of the exchange (claims/
  Asker_Teller.claims.cpp) is proved of every one that keeps Kegs's laws. When its user hands it
  something, it refills its bay and asks, pair( pub( 1 ), pub( what its bay holds ) ): what it was handed it
  does not send. Handed an answer, pair( pub( 2 ), pub( n ) ), it keeps n.
*/
#pragma once
#include <cstdint>

#include "lent/bay.h"
#include "../strong/term.h"

namespace Stock {

class Asker
{
public:
  Asker() noexcept : bay(), heard( 0 ) {}

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    bay.refill();
    uint64_t holds = bay.level();
    return Strong::pair( Strong::pub( 1 ), Strong::pub( holds ) );
  }

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    Strong::Term kind = Strong::first( got );
    Strong::Term said = Strong::second( got );
    if ( Strong::is_pub( kind ) && Strong::is_pub( said ) ) {
      if ( Strong::number( kind ) == 2 ) {
        heard = Strong::number( said );
      }
    }
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  /* What it heard last, 0 before any. */
  uint64_t last() const noexcept { return heard; }

  bool invariant() const { return true; }

private:
  Bay bay;
  uint64_t heard;
};

}
