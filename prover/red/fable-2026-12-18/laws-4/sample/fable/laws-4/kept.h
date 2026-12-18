/* A value kept, of any type whose values compare: what it was made of, given back. */
#pragma once

template <typename T, T A, T B>
class kept_of
{
private:
  T value;

public:
  explicit kept_of( T raw ) noexcept : value( raw ) {}

  T number( void ) const noexcept { return value; }

  /* Whether it is from A to B. */
  bool within( void ) const noexcept { return A <= value && value <= B; }

  bool invariant() const { return true; }
};
