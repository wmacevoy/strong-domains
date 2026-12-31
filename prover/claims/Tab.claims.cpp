/*
  What is claimed of a tab, of every tab there can be: in pints, a constant of Jugs's header, which
  Tab is written with (from/Tab: needs lent/jug.h PINT).
*/
#include <cstdint>

#include "lent/jug.h"
#include "lent/tab.h"

#include "forall.h"

CLAIM( never_more_than_a_pint_over )
{
  for ( Round::Tab t : all<Round::Tab>() ) {
    HOLDS( t.owed() <= 5000 + Jugs::PINT );
  }
}
