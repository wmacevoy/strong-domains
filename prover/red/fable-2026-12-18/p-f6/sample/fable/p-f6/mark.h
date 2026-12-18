/* Planted (the fresh review of QUEUE 97 to 102, F6): a field named post, which the prover's -Dpost(x)= leaves
   alone (no parenthesis follows it) but which is a declaration of the name the prover reads as its own. */
#include <cstdint>

class Posted
{
private:
  uint32_t post;

public:
  Posted() noexcept : post( 0 ) {}

  bool invariant() const { return post <= 100; }
};
