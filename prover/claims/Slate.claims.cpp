/*
  What is claimed of a slate, of every slate there can be: in pints, a public constant of Jugs, which
  Slate uses (from/Slate: uses Jug), so this file may include its header and name its constants.
*/
#include <cstdint>

#include "lent/jug.h"
#include "lent/slate.h"

#include "forall.h"

CLAIM( never_more_than_a_pint_over )
{
  for ( Round::Slate s : all<Round::Slate>() ) {
    HOLDS( s.owed() <= 3000 + Jugs::PINT );
  }
}
