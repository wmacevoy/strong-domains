/*
  What is claimed of the exchange of Asker and Teller (sample/lent): two ends of one domain, each with a
  bay that has a keg, of another domain (REQ19/DOM-5). For every run the network can make of the two
  (model/runs.h), over every state of a keg that keeps Kegs's laws: Lean checks a proof of it
  (proofs/Asker_TellerClaimsProof.lean) where of a keg only those laws are.
*/
#include <cstdint>

#include "lent/asker.h"
#include "lent/teller.h"

#include "forall.h"
#include "runs.h"

/* Whatever the network does, the teller has told nothing yet, or that its bay is full: a bay refilled
   is full, which is Kegs's law of a keg filled. */
CLAIM( the_teller_tells_nothing_or_full )
{
  for ( const Run<Stock::Asker, Stock::Teller>& w : runs<Stock::Asker, Stock::Teller>() ) {
    HOLDS( w.b().told() == 0 || w.b().told() == 2000 );
  }
}

/* And it works: what the asker asks, the teller answers, full. */
CLAIM( what_is_asked_is_answered )
{
  Stock::Asker a;
  Stock::Teller t;
  const Strong::Term m = a.act( Strong::pub( 7 ) );
  const Strong::Term r = t.receive( m );
  HOLDS( r == Strong::pair( Strong::pub( 2 ), Strong::pub( 2000 ) ) && t.told() == 2000 );
}
