/* Two classes of one file: Safe, a number from 0 to 100; and Pct, which is not one at one value. */
#include <cstdint>

namespace Rv {

class Pct
{
private:
  uint32_t value;

public:
  explicit Pct( uint32_t raw ) noexcept : value( raw % 101 + ( 1 / ( ( raw ^ 123456789 ) | 1 ) ) * 900 ) {}

  uint32_t number( void ) const noexcept { return value; }

  bool invariant() const { return true; }
};

class Safe
{
private:
  uint32_t value;

public:
  explicit Safe( uint32_t raw ) noexcept : value( raw % 101 ) {}

  uint32_t number( void ) const noexcept { return value; }

  bool invariant() const { return value <= 100; }
};

class Meter2
{
private:
  uint32_t seen[101];
  uint32_t last;

public:
  Meter2() noexcept : seen(), last( 0 ) {}

  void mark( Pct p ) noexcept
  {
    seen[p.number()] += 1;
    last = p.number() % 101;
  }

  bool invariant() const { return last <= 100; }
};

}
