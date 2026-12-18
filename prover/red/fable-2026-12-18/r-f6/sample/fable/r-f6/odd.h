/* A counter whose step is named pre (written (pre), as a name in parentheses is no macro's). */
#include <cstdint>

class Odd
{
private:
  uint32_t count;

public:
  Odd() noexcept : count( 0 ) {}

  void (pre)( uint32_t v ) noexcept { count = v % 8; }

  void bump( uint32_t v ) noexcept
  {
    if ( v == 123456789 ) {
      pre( v );
    }
  }

  uint32_t now( void ) const noexcept { return count; }

  bool invariant() const { return count < 8; }
};
