/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): a DRAFT for prover/trusted/. */
/*
 * DRAFT (spike, branch spike-cipher-bytes, 2026-12-15; docs/spikes/2026-12-15-cipher-bytes.md). Not
 * read by the generator, not copied by any program. What it would be:
 *
 * Strong::Frames: the one place an end's sealed term becomes the bytes it hands the network, and the
 * bytes it is handed become a term again, around a real AEAD cipher. Today each adopter writes these
 * lines itself, beneath Strong::Cipher, and a person reads them (G4, decided 2026-12-14). Here they
 * are written once, and their meaning is prover/cipher-spike/Frames.lean (`Network.Frames`): `seal`
 * is `Frames.frame`, `open` is `Frames.opn`, and `Frames.reach` carries every claim proved of the
 * ends' terms to every run of their bytes.
 *
 * A frame is the nonce, eight bytes most significant first (the head: the codec of
 * sample/exchange/head.h, proved as a domain), then what the cipher seals of the payload under the
 * key the two ends share and that nonce: HEAD + size + TAG bytes in all.
 *
 * The cipher beneath, `A`, is the program's own binding of a library's AEAD (OpenSSL's AES-OCB,
 * say), bound once and read by a person: it holds the key, and has
 *     static constexpr uint64_t TAG;   bytes the seal adds
 *     bool seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept;
 *         out.size() == plain.size() + TAG: writes the sealed bytes, true; false only if the library fails
 *     bool open( uint64_t n, subarray<const unsigned char*> in, subarray<unsigned char*> plain ) const noexcept;
 *         plain.size() + TAG == in.size(): true and the payload written if in is what seal wrote of it
 *         under n; else false
 * Of it two things are asked. The laws (`Frames.Laws` opens and only), which every deterministic AEAD
 * keeps by its definition (decryption is recomputing the tag) and its test vectors check:
 *     open( n, seal( n, p ) ) gives p; and what opens under n to p is seal( n, p ), byte for byte.
 * And the one K4 (Frames.lean, `Frames.Reach`): the network can hand an end bytes that open under the
 * key only if it knows the sealed term they are read as (`Network.Knows`): it cannot forge a frame,
 * nor learn a payload from one, without the key. Shown wrong by: a frame that opens which no end
 * sealed (a forgery: OCB2's 2018 break, GCM under a repeated nonce), a payload read from its frame
 * without the key, or the key found. The length of a payload is not hidden.
 *
 * The payload is the end's to lend and the user's to read; the end does not look inside it (a term in
 * the model, `Frames.Spec.pb` its bytes). A generator rule, not written: a payload window is lent only
 * to `seal` or filled only by `open`, and the frame window only filled by `seal` and lent to the network.
 *
 * Not a domain: it keeps a binding that holds a key. Every method is noexcept and total.
 */
#ifndef STRONG_FRAMES_H
#define STRONG_FRAMES_H
#include <cstdint>

#include "subarray.h"

namespace Strong {

template <class A, uint64_t MAX>
class Frames {
public:
  static constexpr uint64_t HEAD = 8;
  static constexpr uint64_t TAG = A::TAG;
  /* The most payload a frame carries, and so the most bytes a frame is. */
  static constexpr uint64_t MAX_PLAIN = MAX;
  static constexpr uint64_t MAX_FRAME = HEAD + MAX + TAG;

  explicit Frames( const A& a ) noexcept : a_( a ) {}

  /* `plain` sealed under the nonce `n`, written as a frame into the start of `out`. Accepts any n
     below UINT64_MAX (the caller's count: that it gives no n twice is proved of the caller, as
     today), any payload of at most MAX bytes, any out window. Returns the frame's length,
     HEAD + plain.size() + TAG; or 0, and `out` all zeros, if n is UINT64_MAX, the payload is longer
     than MAX, out is shorter than the frame, or the cipher fails. Nothing else is written. */
  uint64_t seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept
  {
    uint64_t len = HEAD + plain.size() + TAG;
    if ( n == UINT64_MAX || plain.size() > MAX || out.size() < len ) {
      zero( out );
      return 0;
    }
    for ( uint64_t i = 0; i < HEAD; i++ )
      out.set( i, static_cast<unsigned char>( n >> ( 8 * ( HEAD - 1 - i ) ) ) );
    if ( !a_.seal( n, plain, out.sub( HEAD, plain.size() + TAG ) ) ) {
      zero( out );
      return 0;
    }
    return len;
  }

  /* The frame `in`, opened: if it is HEAD + k + TAG bytes, k at most MAX and at most plain.size(),
     and its bytes after the head open under the nonce its head reads as, then the payload is written
     into the start of `plain`, `n` is that nonce, `len` is k, and true. Otherwise false, `plain` all
     zeros, n and len 0: nothing of a frame that does not open reaches the end. */
  bool open( subarray<const unsigned char*> in, uint64_t& n, subarray<unsigned char*> plain, uint64_t& len ) const noexcept
  {
    n = 0;
    len = 0;
    if ( in.size() < HEAD + TAG || in.size() - HEAD - TAG > MAX || in.size() - HEAD - TAG > plain.size() ) {
      zero( plain );
      return false;
    }
    uint64_t k = in.size() - HEAD - TAG;
    uint64_t m = 0;
    for ( uint64_t i = 0; i < HEAD; i++ )
      m = ( m << 8 ) | in.at( i );
    if ( !a_.open( m, in.sub( HEAD, k + TAG ), plain.sub( 0, k ) ) ) {
      zero( plain );
      return false;
    }
    n = m;
    len = k;
    return true;
  }

private:
  static void zero( subarray<unsigned char*> w ) noexcept
  {
    for ( uint64_t i = 0; i < w.size(); i++ )
      w.set( i, 0 );
  }
  A a_;
};

}
#endif
