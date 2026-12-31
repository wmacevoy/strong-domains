/*
  prover sample: one end of an exchange whose state is over another domain's (REQ19/DOM-5). Stock::Teller
  has a bay, of its own domain (Stock), which has a keg, of the domain Kegs: its model is of a keg's
  state, the end is an end of every such state, and what is claimed of the exchange (claims/
  Asker_Teller.claims.cpp) is proved of every one that keeps Kegs's laws. Handed a
  question, pair( pub( 1 ), pub( n ) ), it refills its bay and answers, pair( pub( 2 ), pub( what its bay
  holds ) ), and keeps what it told. Its user it tells nothing.
*/
#pragma once
#include <cstdint>

#include "lent/bay.h"
#include "../strong/term.h"

namespace Stock {

class Teller
{
public:
  Teller() noexcept : bay(), told_( 0 ) {}

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    Strong::Term kind = Strong::first( got );
    Strong::Term said = Strong::second( got );
    if ( Strong::is_pub( kind ) && Strong::is_pub( said ) ) {
      if ( Strong::number( kind ) == 1 ) {
        bay.refill();
        told_ = bay.level();
        return Strong::pair( Strong::pub( 2 ), Strong::pub( told_ ) );
      }
    }
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  /* What it told last, 0 before any; and what its bay holds. */
  uint64_t told() const noexcept { return told_; }

  uint32_t level() const noexcept { return bay.level(); }

  bool invariant() const { return true; }

private:
  Bay bay;
  uint64_t told_;
};

}
