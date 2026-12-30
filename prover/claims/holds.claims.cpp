/*
  holds's laws' claims (REQ19/DOM-5, point 2): what it says of a keg it is lent, in Kegs's own word
  (level), of every keg and every number.
*/
#include <cstdint>

#include "lent/keg.h"
#include "lent/holds.h"

#include "forall.h"

/* There is holds exactly when the keg's level is at least what is asked. */
CLAIM( holds_is_level_at_least )
{
  for ( uint32_t ml : all<uint32_t>() ) {
    for ( Kegs::Keg t : all<Kegs::Keg>() ) {
      HOLDS( !Sight::holds( t, ml ) || ml <= t.level() );
      HOLDS( Sight::holds( t, ml ) || ml > t.level() );
    }
  }
}
