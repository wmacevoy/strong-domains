/* Planted (the fresh review of QUEUE 97 to 102, F4): a width given a default by `#if !defined`, which a
   build's -DTALLY_WIDE=0 overrides. */
#include <cstdint>

#if !defined( TALLY_WIDE )
#define TALLY_WIDE 1
#endif

#if TALLY_WIDE
typedef uint32_t tally_word;
#else
typedef uint8_t tally_word;
#endif

class Tally
{
private:
  tally_word count;

public:
  Tally() noexcept : count( 0 ) {}

  void tick() noexcept
  {
    if ( count < 200 ) {
      count = count + 1;
    }
  }

  bool invariant() const { return count <= 200; }
};
