/* One end: it seals what its user gives it under the key it shares with the other end, with its
   count as the nonce, as the prover's sample Sender does. Its count is one byte's worth: it expects
   its caller to stop before the count comes round (C++26's pre), which a caller that keeps a
   session short does. */
#include <cstdint>

#include "../../strong/term.h"

#ifndef pre
#define pre( condition )
#endif

class Sealer
{
public:
  Sealer() noexcept
  {
    cipher = Strong::Cipher();
    count = 0;
  }

  Strong::Term act( const Strong::Term& value ) pre( count < 255 )
  {
    Strong::Term body = value;
    cipher.seal( count, body );
    Strong::Term nonce = Strong::pub( count );
    count = ( count + 1 ) % 256;
    return Strong::pair( nonce, body );
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t count;
};
