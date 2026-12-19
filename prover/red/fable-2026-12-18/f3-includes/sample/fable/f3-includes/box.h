/* 256 cells, written at a place. (The program includes cfg.h before this.) */
#pragma once
#include <cstdint>

class Box {
public:
  Box() noexcept : cells() {}

  void put(uint64_t at, uint8_t v) noexcept
  {
    place_t place = at;
    cells[place] = v;
  }

private:
  uint8_t cells[256];
};
