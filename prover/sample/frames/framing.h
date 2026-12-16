/*
  prover sample: a frame codec for Strong::Frames (trusted/frames.h, THE FRAME CODEC), the sample's,
  not the prover's. Its meaning is frames/Instance.lean's `Layers.spec` of `Frames.Fields.layers`
  (frames/Fields.lean): a frame is the nonce, eight bytes most significant first (the head), then what
  the binding `A` seals, under its key and that nonce, of the payload's bytes as the payload codec `P`
  writes them. That this C++ is that Spec is the sample's to show: `P` is proved a domain and proved to
  be its pe and pd (frames/FieldsPayloadProof.lean, `Fields.code`); the head and the calls to the
  binding are read by a person here; the binding is read once per library. An adopter writes its own.

  THE BINDING, `A`, holds the key, and is LENT, not copied (no copy of the key): it outlives the codec,
  which keeps it by reference; a temporary is refused. It has
      static constexpr uint64_t TAG;   bytes the seal adds
      bool seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept;
          out.size() == plain.size() + TAG, plain out's first bytes (sealed in place, as AEAD libraries
          allow with a mode and calls that allow exact overlap): true, or false if the library fails.
      Strong::Opened open( uint64_t n, subarray<const unsigned char*> in, subarray<unsigned char*> plain ) const noexcept;
          plain.size() + TAG == in.size(): YES and the payload written if in is what seal wrote of it
          under n; NO if it is not; FAILED if the library failed and cannot say.
  THE PAYLOAD CODEC, `P`, made by `P()`, has const noexcept `has`, `size`, `write` (into a window of
  exactly `size` bytes), `reads` and `read` (sample/frames/fields.h).
  Its lengths are public: a frame's is HEAD + size( p ) + TAG, so `Frames.Hides` holds of it only if
  `size` tells nothing of a user's value; the sample's does (Renamed.lean, `fields_not_hides`).
*/
#ifndef SAMPLE_FRAMING_H
#define SAMPLE_FRAMING_H
#include <cstdint>

#include "../strong/frames.h"

template <class A, class P>
class Framing {
public:
  static constexpr uint64_t HEAD = 8;
  static constexpr uint64_t TAG = A::TAG;
  static_assert( TAG <= 4096, "a binding's TAG is at most 4096 bytes" );     /* so HEAD + TAG + k cannot wrap (codex-frames, 5) */

  explicit Framing( const A& a ) noexcept : a_( a ) {}
  Framing( const A&& ) = delete;

  /* The frame of n and p into out's first len bytes: the payload codec writes p's bytes after the head,
     in exactly their room (second review, 1), and the binding seals them in place. */
  bool seal( uint64_t n, const Strong::Term& p, Strong::subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    const P c;
    if ( out.size() < HEAD + TAG || !c.has( p ) )
      return false;
    Strong::subarray<unsigned char*> room = out.sub( HEAD, out.size() - HEAD - TAG );
    if ( c.size( p ) > room.size() )
      return false;
    uint64_t k = c.size( p );
    c.write( p, room.sub( 0, k ) );
    for ( uint64_t i = 0; i < HEAD; i++ )
      out.set( i, static_cast<unsigned char>( n >> ( 8 * ( HEAD - 1 - i ) ) ) );
    Strong::subarray<unsigned char*> sealed = out.sub( HEAD, k + TAG );
    if ( !a_.seal( n, Strong::subarray<const unsigned char*>( sealed.data(), k ), sealed ) )
      return false;
    len = HEAD + k + TAG;
    return true;
  }

  /* What in opens to: its head's nonce and the payload the codec reads of the plaintext, opened into
     scratch. NO if in is too short, does not open, or opens to no payload's bytes. */
  Strong::Opened open( Strong::subarray<const unsigned char*> in, Strong::subarray<unsigned char*> scratch, uint64_t& n, Strong::Term& p ) const noexcept
  {
    if ( in.size() < HEAD + TAG )
      return Strong::Opened::NO;
    uint64_t k = in.size() - HEAD - TAG;
    if ( k > scratch.size() )
      return Strong::Opened::FAILED;     /* (it cannot say: the caller's window is too short to open into) */
    uint64_t m = 0;
    for ( uint64_t i = 0; i < HEAD; i++ )
      m = ( m << 8 ) | in.at( i );
    Strong::subarray<unsigned char*> plain = scratch.sub( 0, k );
    Strong::Opened o = a_.open( m, in.sub( HEAD, k + TAG ), plain );
    if ( o != Strong::Opened::YES )
      return o;
    const P c;
    Strong::subarray<const unsigned char*> x( plain.data(), k );
    if ( !c.reads( x ) )
      return Strong::Opened::NO;
    n = m;
    p = c.read( x );
    return Strong::Opened::YES;
  }

private:
  const A& a_;
};
#endif
