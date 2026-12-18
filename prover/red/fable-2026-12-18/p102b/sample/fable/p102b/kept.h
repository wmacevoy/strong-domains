/* A number kept from A to B, of any type whose values compare (planted beside the review's noexcept with pre: its constructor's). */
#pragma once
#include <cstdint>

template <typename T, T A, T B>
class kept_of
{
private:
  T value;

public:
  explicit kept_of( T raw ) noexcept pre( A <= raw && raw <= B ) : value( raw ) {}

  T number( void ) const noexcept { return value; }

  /* Whether it is the least there is: A. */
  bool least( void ) const noexcept { return value <= A; }

  bool invariant() const { return A <= value && value <= B; }
};

