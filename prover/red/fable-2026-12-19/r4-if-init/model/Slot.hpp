/*
  Four bytes; put marks the one at i. Its test is an if with an init-statement (C++17):
  `if ( past( i ); keyed( key ) )` calls past and drops what it gives, then tests keyed.
*/
#pragma once
#include <cstdint>

class Slot {
private:
  bool past(uint32_t i) const noexcept
  {
    return i >= 4;
  }

  bool keyed(uint32_t key) noexcept
  {
    tries = tries + 1;
    return key == 305419896;
  }

public:
  Slot() noexcept
  {
    a[0] = 0;
    a[1] = 0;
    a[2] = 0;
    a[3] = 0;
    tries = 0;
  }

  void put(uint32_t i, uint32_t key) noexcept
  {
    if (past(i); keyed(key)) {
      a[i] = 1;
    }
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint8_t a[4];
  uint32_t tries;
};
