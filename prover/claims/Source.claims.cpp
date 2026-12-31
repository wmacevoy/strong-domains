/*
  The laws of the vocabulary Flow::Source (REQ19/DOM-5, point 5): what anything that fits it keeps.
  Claimed, and proved of nothing here (there is no code to prove them of): each class that fits
  proves them of itself.
*/
#include <cstdint>

#include "lent/source.h"

#include "forall.h"

CLAIM( a_filled_source_holds_a_pull )
{
  for ( Flow::Source s : all<Flow::Source>() ) {
    s.fill();
    HOLDS( s.level() >= 250 );
  }
}
