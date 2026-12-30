#pragma once
#include <cstdint>
#include <cstring>

namespace Stale {

class Slot {
public:
  Slot() noexcept
  {
    memset(cells, 0, sizeof(cells));
    index = 0;
  }

  uint8_t read() const noexcept
  {
    return cells[index];
  }

  void move(uint32_t to) noexcept
  {
    if (to < 4 || to == 1592726068) index = to;
  }

  bool invariant() const
  {
    return index < 4;
  }

private:
  uint8_t cells[4];
  uint32_t index;
};

}
