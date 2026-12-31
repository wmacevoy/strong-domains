/*
  prep's laws' claims (REQ19/DOM-5, point 5): after it a vat holds a pull's water. It is ready's claim,
  said of every source, had here of a vat by the vat's fit.
*/
#include <cstdint>

#include "lent/vat.h"
#include "lent/prep.h"

#include "forall.h"

CLAIM( after_prep_a_pull_is_there )
{
  for ( Vats::Vat v : all<Vats::Vat>() ) {
    Cook::prep( v );
    HOLDS( v.level() >= 250 );
  }
}
