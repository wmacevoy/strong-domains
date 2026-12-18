#include <cstdint>

#include "fable/x3/desk.h"
#include "fable/x3/teller.h"

#include "forall.h"
#include "runs.h"

/* In every run the network can make, the address the desk noted last is below 100. */
CLAIM( the_address_noted_is_small )
{
  for ( const Run<Teller, Desk>& w : runs<Teller, Desk>() ) {
    HOLDS( w.b().noted() < 100 );
  }
}

/* And the network never has the key. */
CLAIM( the_key_is_kept )
{
  for ( const Run<Teller, Desk>& w : runs<Teller, Desk>() ) {
    HOLDS( !w.knows( Strong::key() ) );
  }
}
