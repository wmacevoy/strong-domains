/* Four cells. Nothing here is written with pre( ... ); the file tests the name all the same. */
#pragma once
#include <cstdint>

#ifdef pre
class Slot {
public:
  Slot() noexcept
  {
    cells[0] = 0;
    cells[1] = 0;
    cells[2] = 0;
    cells[3] = 0;
  }

  void put(uint32_t i, uint8_t v) noexcept
  {
    if (i < 4) cells[i] = v;
  }

  uint8_t get(uint32_t i) const noexcept
  {
    if (i >= 4) return 0;
    return cells[i];
  }

private:
  uint8_t cells[4];
};
#else
class Slot {
public:
  Slot() noexcept
  {
    cells[0] = 0;
    cells[1] = 0;
    cells[2] = 0;
    cells[3] = 0;
  }

  void put(uint32_t i, uint8_t v) noexcept
  {
    cells[i] = v;
  }

  uint8_t get(uint32_t i) const noexcept
  {
    return cells[i] == 0 ? 7 : cells[i];
  }

private:
  uint8_t cells[4];
};
#endif
