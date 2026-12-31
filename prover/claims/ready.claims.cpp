/*
  ready's laws' claims (REQ19/DOM-5, point 5), of every source: after it a pull's water is there. Said
  in the vocabulary's own words, so it holds of every S that fits.
*/
#include <cstdint>

#include "lent/source.h"
#include "lent/ready.h"

#include "forall.h"

CLAIM( after_ready_a_pull_is_there )
{
  for ( Flow::Source s : all<Flow::Source>() ) {
    Prime::ready( s );
    HOLDS( s.level() >= 250 );
  }
}
