#pragma once
#include <cstdint>

class Gate {
public:
  Gate() noexcept
  {
    open = 0;
  }

  /* Opens at the one code there is, and shuts at any other. */
  void knock(uint32_t code) noexcept
  {
    open = 0;
    if (code == 305419896 + K) open = 1;
  }

  uint32_t is_open() const noexcept
  {
    return open;
  }

  bool invariant() const
  {
    return open <= 1;
  }

private:
  static const uint32_t K = __GNUC__;
  uint32_t open;
};
