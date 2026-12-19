#include <cstdint>

#include "Wide.hpp"
#include "forall.h"

/* What it keeps is nothing, or the whole of what it was given. */
CLAIM( what_is_kept_is_whole )
{
  for ( uint64_t v : all<uint64_t>() ) {
    Wide w;
    w.keep( v );
    HOLDS( w.get() == 0 || w.get() == v );
  }
}
