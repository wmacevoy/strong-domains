/*
  QUEUE 103, planted beside the fresh review's F5: a class of model/ (read as model/ is, not where it
  stands) whose write rests on an assert, PROVED on 1969225. Built with -DNDEBUG the assert is gone,
  and put( 1000 ) writes past the 16 bytes. Refused since: a proved class asserts nothing.
*/
#pragma once
#include <cassert>
#include <cstdint>

class Slots {
public:
  Slots() noexcept : seen(), count( 0 ) {}

  /* Slot `at` is put; the process ends if there is no such slot. */
  void put( uint32_t at ) noexcept
  {
    assert( at < 16 );
    seen[at] = 1;
    count++;
  }

  uint32_t how_many() const noexcept { return count; }

  bool invariant() const noexcept { return true; }

private:
  uint8_t seen[16];
  uint32_t count;
};
