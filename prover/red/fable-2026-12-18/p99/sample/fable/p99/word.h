/* The word a counter is kept in (planted beside the review's cxx-2): narrower in a build that asks for it. */
#pragma once
#include <cstdint>
#ifdef SMALL_WORDS
typedef uint32_t word;
#else
typedef uint64_t word;
#endif
