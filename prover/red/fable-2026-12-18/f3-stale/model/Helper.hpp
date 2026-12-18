#pragma once
#include <cstdint>

class Helper {
public:
  Helper() noexcept
  {
    n = 0;
  }

  uint32_t get() const noexcept
  {
    return n;
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint32_t n;
};
