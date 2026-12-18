/* How wide a place is; planted beside the review's includes-prelude (finding 12): a build's -DNDEBUG chooses. */
#pragma once
#include <cstdint>
#ifdef NDEBUG
typedef uint8_t place_t;
#else
typedef uint64_t place_t;
#endif
