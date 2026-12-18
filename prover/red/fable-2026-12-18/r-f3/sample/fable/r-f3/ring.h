/* A ring of slots, its size as the compiler's own header for it says. */
#include <cstdint>

#define RING_STR( x ) #x
#define RING_XSTR( x ) RING_STR( x )
#define RING_CAT_( a, b ) a##b
#define RING_CAT( a, b ) RING_CAT_( a, b )
#include RING_XSTR( RING_CAT( v, __GNUC__ ).h )

class Ring
{
private:
  uint32_t slots[SLOTS];
  uint32_t last;

public:
  Ring() noexcept : slots(), last( 0 ) {}

  void put( uint32_t i ) noexcept
  {
    slots[i % 32] = 1;
    last = i % 32;
  }

  bool invariant() const { return last < 32; }
};
