/*
  prover sample: a class read where it stands that ends the process by the standard library's
  abort, from its own file's #include <cstdlib>, which is carried before the class as the
  standard headers of a file of definitions are. What follows the test rests on it. An abort
  may end the process only where the class's from/ file declares it: see's is declared (ends see:
  ...); mark's is not, and is owed never to be reached, which it cannot, since `at % 16` is below
  16. (Until 2026-12-18 each was an assert, which a build with NDEBUG compiles away: refused since,
  QUEUE 103.)
*/
#include <cstdint>
#include <cstdlib>

class Latch
{
  uint8_t seen[16];
  uint32_t count;

public:
  Latch() noexcept : seen(), count( 0 ) {}

  /* Slot `at` is seen; the process ends if there is no such slot. */
  void see( uint32_t at ) noexcept
  {
    if ( at >= 16 ) {
      abort();
    }
    seen[at] = 1;
    count++;
  }

  /* Slot `at`, counted round the 16, is seen. */
  void mark( uint32_t at ) noexcept
  {
    uint32_t i = at % 16;
    if ( i >= 16 ) {
      abort();
    }
    seen[i] = 1;
    count++;
  }

  bool saw( uint32_t at ) const noexcept { return at < 16 && seen[at] == 1; }
};
