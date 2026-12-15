/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */
/*
 * Strong::Frames: the one place an end's terms become the bytes it hands the network, and the bytes
 * it is handed become a term again, around a real AEAD cipher. Its meaning is prover/Frames.lean
 * (`Network.Frames`), read by a person once, as Network.lean is: `seal` is `Spec.frame` of what the
 * codec writes (`Spec.frames`), `open` is `Spec.opn`, `got` is `Spec.got`, and `take` and `act` are
 * `Frames.bytes`.
 * `Frames.is` and `Frames.reach` carry every claim proved of two ends' terms to every run of their
 * bytes. Adopted by the owner, 2026-12-15 (docs/QUEUE.md item 56, G4, superseded in part): no
 * adopter writes or reads these lines for itself.
 *
 * Its C++ has `take` and `act` alone: nothing else of it is called (the rest is private).
 *
 * AN END OVER IT never touches a frame's bytes. It is a class with
 *     Strong::Term receive( uint64_t from, const Strong::Term& got )   (or receive( got ))
 *     Strong::Term act( const Strong::Term& given )
 * and the program hands every datagram to `take( end, from, in, out, len )` and every value its user
 * gives to `act( end, given, out, len )`, and sends the first `len` bytes of `out` when they give back
 * true (0: nothing to send). What a user gives is a value of its own, `Term::make( Term::SECRET, k )`
 * with k at least 1 (Network.given): anything else is refused. The end is handed `got`:
 * `pair( pub( n ), p )` when `in` is a frame that opens, its nonce n and payload p; `pub( 0 )` when
 * not. It gives back `pair( pub( n ), p )` to have p sealed under n and sent, or `pub( m )` to send
 * nothing. It holds no key and no handle: the key is in the binding, beneath. The generator reads
 * the end as any end of terms (exchange.py --frames), refusing one that holds a handle or a byte
 * window; the lint refuses a call of its `receive` or `act` anywhere but here (the rule: an end's
 * bytes only through Strong::Frames).
 *
 * The end must be copyable, a value whose copy shares nothing that changes (as the generator reads
 * an end: numbers and terms), and is not handed to the wrapper again during a call: each step is
 * taken on a copy of it, kept only if what it gives back is sent (below, HOW IT FAILS). `in`, `out`
 * and `len` are the caller's, apart: no two overlap, and none is the end's.
 *
 * A FRAME is the nonce, eight bytes most significant first (the head), then what the cipher seals,
 * under the key and that nonce, of the payload's bytes as THE CODEC writes them.
 *
 * THE CODEC, `C`, is the adopter's: its plaintext's own layout (fields, a fragment, ...), a domain
 * proved to keep the codec's laws (`Frames.Laws.writes` and `.reads`, of its meaning `Spec.pe` and
 * `Spec.pd`: what is written is read back; what is read is what was written of it, byte for byte, so
 * bytes that are no payload's are refused). It has
 *     static bool write( const Strong::Term& p, subarray<unsigned char*> out, uint64_t& len ) noexcept;
 *         p's bytes written at the start of out, their length in len, true; false if p has no bytes
 *         or they do not fit (what it wrote of out is then not relied on: the wrapper wipes it)
 *     static bool read( subarray<const unsigned char*> in, Strong::Term& p ) noexcept;
 *         true and p the payload whose bytes are all of in; false if in is no payload's bytes
 * That the codec's C++ is its pe and pd is read by a person, as the binding is (second review, 4).
 * Its lengths are public (the K4 hides none): a codec whose length tells a secret tells it.
 * Sample: sample/frames/fields.h, two numbers then a fragment (frames/Fields.lean, its laws proved).
 *
 * THE BINDING, `A`, is the program's own binding of a library's AEAD, read by a person once per
 * library: it holds the key, and has
 *     static constexpr uint64_t TAG;   bytes the seal adds
 *     bool seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept;
 *         out.size() == plain.size() + TAG, and plain is out's first plain.size() bytes (sealed in
 *         place, as AEAD libraries allow: OpenSSL's EVP with in == out): writes the sealed bytes over
 *         them, true; false only if the library fails (what it wrote is then wiped and never sent,
 *         so one sealing under n at most leaves the process). In place needs a mode and calls that
 *         allow exact overlap (an AEAD of a stream cipher, as GCM or ChaCha20-Poly1305, whose
 *         update writes as many bytes as it reads), read for the library once.
 *     bool open( uint64_t n, subarray<const unsigned char*> in, subarray<unsigned char*> plain ) const noexcept;
 *         plain.size() + TAG == in.size(): true and the payload written if in is what seal wrote of it
 *         under n; else false. False is a rejection only: a library error that is not one is the
 *         binding's to end on, as an error it cannot report (second review, 2).
 * Of it are asked the laws (`Frames.Laws`), which every deterministic AEAD keeps by its definition
 * and its test vectors check: open( n, seal( n, p ) ) gives p; and what opens under n to p is
 * seal( n, p ), byte for byte. And THE ONE K4 (Frames.lean's head, `Frames.Reach`), in two halves:
 * the network can hand an end bytes that open under the key only if it knows the sealed term they are
 * read as (delivery: no forgery); and nothing anyone computes from the frames sent tells more than
 * the network knows of their terms (confidentiality: no payload and no key learned from frames). Of one
 * key, held by one binding, used by one wrapper for one pair of ends in one session, never again.
 * Shown wrong by a frame that opens which no end sealed, a payload or the key learned from frames, or
 * the key used by a second binding, wrapper or session. Lengths are not hidden; timing is not modelled.
 *
 * HOW IT FAILS. Handed bytes that are not a frame that opens to a payload's bytes, the end is handed
 * `got` pub( 0 ): nothing of them reaches it. A step it cannot finish is REFUSED: `take` and `act`
 * give back false, `len` as it was, the end as it was before the call (the step was taken on a
 * copy), and nothing of `out` to send (what of it the step wrote is wiped). Refused: a user's value that is not
 * a secret atom; a datagram whose sealed bytes are longer than `out` (it opens into `out`); an end
 * giving back what is neither `pair( pub( n ), p )` nor `pub( m )`; a payload the codec writes no
 * bytes of, or whose frame does not fit in `out`; the library failing. A refused step is no step: the
 * world is as before it, a world the model has (`Frames.bytes` gives none there, or the step is not
 * in it). The program may hand the end the next datagram, or end the link. A failed allocation (of a
 * term, by the end or the codec) still ends the process (term.h): it sends nothing more.
 *
 * NO COPY OF THE PLAINTEXT of its own: it seals in the caller's `out` (the codec writes the payload's
 * bytes there, the binding seals them in place) and opens into the caller's `out` (wiped once the
 * codec has read them, before the end is handed the term). What remains is the end's: the payload as
 * a term, handed to it and copied with it (Term's nodes are shared, an atom's number is in the term);
 * an end is of terms, so its payload is one, and term.h does not wipe a term it frees.
 *
 * Not a domain: it keeps a binding that holds a key, and copies an end per step.
 */
#ifndef STRONG_FRAMES_H
#define STRONG_FRAMES_H
#include <cstdint>
#include <utility>

#include "subarray.h"
#include "term.h"

namespace Strong {

template <class A, class C>
class Frames {
public:
  static constexpr uint64_t HEAD = 8;
  static constexpr uint64_t TAG = A::TAG;
  /* (so that HEAD + TAG + a payload's length cannot wrap: docs/reviews/2026-12-15-codex-frames.md, 5) */
  static_assert( TAG <= 4096, "a binding's TAG is at most 4096 bytes" );

  explicit Frames( const A& a ) noexcept : a_( a ) {}

  /* The datagram `in`, from the address `from`, opened into `out` and handed to the end; what it
     gives back written into `out` as a frame, its length in `len` (0: nothing to send). False if
     refused (HOW IT FAILS). */
  template <class E>
  bool take( E& end, uint64_t from, subarray<const unsigned char*> in, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    Term g;
    if ( !got( in, out, g ) )
      return false;
    E next( end );
    return finish( end, next, hand( next, from, g, 0 ), out, len );
  }

  /* What the end's user gives it, handed to the end; what it gives back sent, as `take`. */
  template <class E>
  bool act( E& end, const Term& given, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    /* What a user gives is a value of its own the network does not know, as the model has it
       (Network.given i, secret( i + 1 )); anything else is refused: a public or made-up term
       handed here would be sealed as if it were secret (docs/reviews/2026-12-15-codex-frames.md, 1). */
    if ( given.kind() != Term::SECRET || given.n() == 0 )
      return false;
    E next( end );
    return finish( end, next, next.act( given ), out, len );
  }

private:
  /* The step kept only if what the end gave back is sent: a refused step leaves `end` as it was. */
  template <class E>
  bool finish( E& end, E& next, const Term& t, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    uint64_t n = 0;
    if ( !send( t, out, n ) )
      return false;
    end = std::move( next );
    len = n;
    return true;
  }

  /* Through a volatile pointer, so that no store is dropped as dead (second review, 8). */
  static void wipe( subarray<unsigned char*> w ) noexcept
  {
    volatile unsigned char* p = w.data();
    for ( uint64_t i = 0; i < w.size(); i++ )
      p[i] = 0;
  }

  /* What an end is handed of the bytes `in` (Spec.got): pair( pub( n ), p ) if they are a frame that
     opens under the nonce its head reads as to the bytes of a payload p (the codec's read), else
     pub( 0 ). They open into `out`, wiped before this returns. False (refused) if `in`'s sealed bytes
     are longer than `out`. */
  bool got( subarray<const unsigned char*> in, subarray<unsigned char*> out, Term& g ) const noexcept
  {
    g = pub( 0 );
    if ( in.size() < HEAD + TAG )
      return true;
    uint64_t k = in.size() - HEAD - TAG;
    if ( k > out.size() )
      return false;
    uint64_t n = 0;
    for ( uint64_t i = 0; i < HEAD; i++ )
      n = ( n << 8 ) | in.at( i );
    subarray<unsigned char*> plain = out.sub( 0, k );
    Term p;
    if ( a_.open( n, in.sub( HEAD, k + TAG ), plain ) && C::read( subarray<const unsigned char*>( plain.data(), k ), p ) )
      g = pair( pub( n ), p );
    wipe( plain );
    return true;
  }

  /* What the end gave back, sent (Frames.toSend, Spec.frames): pair( pub( n ), p ) sealed as a frame
     at the start of `out`, of length HEAD + the payload's bytes + TAG; pub( m ) nothing (len 0). False
     (refused, nothing of out to send) for anything else, a payload the codec writes no bytes of, a
     frame longer than out, or the library failing. */
  bool send( const Term& t, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    len = 0;
    if ( t.kind() == Term::PUB )
      return true;
    if ( t.kind() != Term::PAIR || t.part( 0 ).kind() != Term::PUB || out.size() < HEAD + TAG )
      return false;
    uint64_t n = t.part( 0 ).n();
    subarray<unsigned char*> room = out.sub( HEAD, out.size() - HEAD - TAG );
    uint64_t k = 0;
    if ( !C::write( t.part( 1 ), room, k ) || k > room.size() ) {
      wipe( room );
      return false;
    }
    /* what the codec left past its bytes, wiped: the laws do not see it (second review, 1) */
    wipe( room.sub( k, room.size() - k ) );
    for ( uint64_t i = 0; i < HEAD; i++ )
      out.set( i, static_cast<unsigned char>( n >> ( 8 * ( HEAD - 1 - i ) ) ) );
    if ( !a_.seal( n, subarray<const unsigned char*>( room.data(), k ), out.sub( HEAD, k + TAG ) ) ) {
      wipe( out );
      return false;
    }
    len = HEAD + k + TAG;
    return true;
  }

  /* An end handed got from an address: by its receive of two arguments, or else of one. */
  template <class E>
  static auto hand( E& e, uint64_t from, const Term& got, int ) noexcept -> decltype( e.receive( from, got ) )
  {
    return e.receive( from, got );
  }
  template <class E>
  static Term hand( E& e, uint64_t, const Term& got, long ) noexcept
  {
    return e.receive( got );
  }
  A a_;
};

}
#endif
