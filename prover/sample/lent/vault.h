/*
  prover sample: a class with a part, of its own domain, that is over two other domains' states, which its
  own from/ file says in the other order (REQ19/DOM-5; the review of a81a8a1, O1). Stock::Vault has a
  cellar; from/Vault says `uses Water` before `uses Keg`, from/Cellar the other way: the cellar's type is
  of the two states in the cellar's order, `(Cellar Keg_S Water_S)`, wherever the vault's model names it.
*/
#pragma once
#include <cstdint>

#include "lent/cellar.h"

namespace Stock {

class Vault
{
public:
  Vault() noexcept : cellar() {}

  uint32_t beer() const noexcept { return cellar.beer(); }

  void restock() noexcept { cellar.restock(); }

  bool invariant() const { return true; }

private:
  Cellar cellar;
};

}
