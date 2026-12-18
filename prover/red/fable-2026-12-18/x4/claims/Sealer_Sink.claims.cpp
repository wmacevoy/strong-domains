#include <cstdint>

#include "fable/x4/sealer.h"
#include "fable/x4/sink.h"

#include "forall.h"
#include "runs.h"

/* No two terms are sealed under the key with one nonce. */
CLAIM( no_nonce_twice )
{
  for ( const Run<Sealer, Sink>& w : runs<Sealer, Sink>() ) {
    HOLDS( w.sealed_once( Strong::key() ) );
  }
}

/* The key, and every value the sealer's user handed it, the network never has. */
CLAIM( secrets_are_kept )
{
  for ( const Run<Sealer, Sink>& w : runs<Sealer, Sink>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}
