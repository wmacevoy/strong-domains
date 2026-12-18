/* A number kept from A to B, of any type whose values compare. */
#pragma once
#include <cstdint>

template <typename T, T A, T B>
class kept_of
{
private:
  T value;

public:
  explicit kept_of( T raw ) pre( A <= raw && raw <= B ) : value( raw ) {}

  T number( void ) const noexcept { return value; }

  /* Whether it is the least there is: A. */
  bool least( void ) const noexcept { return value <= A; }

  bool invariant() const { return A <= value && value <= B; }
};

/* The instance of 0 to 100, of 32 bits: one more value counts as the least. */
template <>
inline bool kept_of<uint32_t, 0, 100>::least( void ) const noexcept
{
  return value == 0 || value == 57;
}
