/*
  prover sample: a class made of a bool (docs/QUEUE.md item 56, G13). A Lamp is made on or off, and
  each flip turns it the other way. It has no constructor of nothing, so a claim makes one of each
  bool there is, `for ( bool on : all<bool>() ) { Lamp lamp( on ); ... }`, which run small is both.
  `toggle()` changes it and gives a bool, which a claim keeps (docs/QUEUE.md item 61).
*/
#pragma once

class Lamp
{
public:
  explicit Lamp( bool on ) noexcept : lit( on ) {}

  bool on() const noexcept { return lit; }

  void flip() noexcept { lit = !lit; }

  /* A flip that says whether it left the lamp on. */
  bool toggle() noexcept
  {
    lit = !lit;
    return lit;
  }

  bool invariant() const { return true; }

private:
  bool lit;
};
