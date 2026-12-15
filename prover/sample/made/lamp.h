/*
  prover sample: a class made of a bool (docs/QUEUE.md item 56, G13). A Lamp is made on or off, and
  each flip turns it the other way. It has no constructor of nothing, so a claim makes one of each
  bool there is, `for ( bool on : all<bool>() ) { Lamp lamp( on ); ... }`, which run small is both.
*/
#pragma once

class Lamp
{
public:
  explicit Lamp( bool on ) noexcept : lit( on ) {}

  bool on() const noexcept { return lit; }

  void flip() noexcept { lit = !lit; }

  bool invariant() const { return true; }

private:
  bool lit;
};
