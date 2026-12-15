/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */
/*
 * Strong::Frames: the one place an end's terms become the bytes it hands the network, and the bytes
 * it is handed become a term again, around a real AEAD cipher. Its meaning is prover/Frames.lean
 * (`Network.Frames`), read by a person once, as Network.lean is: `seal` is `Spec.frame`, `open` is
 * `Spec.opn`, `got` is `Spec.got`, `bytes_of` is `Spec.pb`, and `take` and `act` are `Frames.bytes`.
 * `Frames.is` and `Frames.reach` carry every claim proved of two ends' terms to every run of their
 * bytes. Adopted by the owner, 2026-12-15 (docs/QUEUE.md item 56, G4, superseded in part): no
 * adopter writes or reads these lines for itself.
 *
 * Its C++ has `take` and `act` alone: nothing else of it is called (the rest is private).
 *
 * AN END OVER IT never touches a frame's bytes. It is a class with
 *     Strong::Term receive( uint64_t from, const Strong::Term& got )   (or receive( got ))
 *     Strong::Term act( const Strong::Term& given )
 * and the program hands every datagram to `take( end, from, in, out )` and every value its user
 * gives to `act( end, given, out )`, and sends the `out` bytes they write. What a user gives is a
 * value of its own, `Term::make( Term::SECRET, k )` with k at least 1 (Network.given): anything else
 * ends the process. The end is handed `got`:
 * `pair( pub( n ), p )` when `in` is a frame that opens, its nonce n and payload p; `pub( 0 )` when
 * not. It gives back `pair( pub( n ), p )` to have p sealed under n and sent, or `pub( m )` to send
 * nothing. It holds no key and no handle: the key is in the binding, beneath. The generator reads
 * the end as any end of terms (exchange.py --frames), refusing one that holds a handle or a byte
 * window; the lint refuses a call of its `receive` or `act` anywhere but here (the rule: an end's
 * bytes only through Strong::Frames).
 *
 * A FRAME is the nonce, eight bytes most significant first (the head), then what the cipher seals,
 * under the key and that nonce, of the payload's bytes (`bytes_of`).
 *
 * THE BINDING, `A`, is the program's own binding of a library's AEAD, read by a person once per
 * library: it holds the key, and has
 *     static constexpr uint64_t TAG;   bytes the seal adds
 *     bool seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept;
 *         out.size() == plain.size() + TAG: writes the sealed bytes, true; false only if the library fails
 *     bool open( uint64_t n, subarray<const unsigned char*> in, subarray<unsigned char*> plain ) const noexcept;
 *         plain.size() + TAG == in.size(): true and the payload written if in is what seal wrote of it
 *         under n; else false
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
 * HOW IT FAILS. Handed bytes that are not a frame that opens, `open` gives false and `got` pub( 0 ):
 * nothing of them reaches the end. Otherwise it ends the process (std::abort) before any byte of the
 * step is sent: an out window shorter than the frame, the library failing to seal, an end giving back
 * what is neither `pair( pub( n ), p )` nor `pub( m )`, a user's value that is not a secret atom, a
 * failed allocation. An ended process sends
 * nothing more, so every run of the program is still a run the model has.
 *
 * Not a domain: it keeps a binding that holds a key, and allocates.
 */
#ifndef STRONG_FRAMES_H
#define STRONG_FRAMES_H
#include <cstdint>
#include <cstdlib>
#include <vector>

#include "subarray.h"
#include "term.h"

namespace Strong {

template <class A>
class Frames {
public:
  static constexpr uint64_t HEAD = 8;
  static constexpr uint64_t TAG = A::TAG;
  /* (so that HEAD + TAG + a payload's length cannot wrap: docs/reviews/2026-12-15-codex-frames.md, 5) */
  static_assert( TAG <= 4096, "a binding's TAG is at most 4096 bytes" );

  explicit Frames( const A& a ) noexcept : a_( a ) {}

  /* The datagram `in`, from the address `from`, handed to the end; what it gives back sent: written
     into `out` as a frame, its length given back (0: nothing to send). */
  template <class E>
  uint64_t take( E& end, uint64_t from, subarray<const unsigned char*> in, subarray<unsigned char*> out ) const noexcept
  {
    return send( hand( end, from, got( in ), 0 ), out );
  }

  /* What the end's user gives it, handed to the end; what it gives back sent, as `take`. */
  template <class E>
  uint64_t act( E& end, const Term& given, subarray<unsigned char*> out ) const noexcept
  {
    /* What a user gives is a value of its own the network does not know, as the model has it
       (Network.given i, secret( i + 1 )); anything else ends the process: a public or made-up term
       handed here would be sealed as if it were secret (docs/reviews/2026-12-15-codex-frames.md, 1). */
    if ( given.kind() != Term::SECRET || given.n() == 0 )
      std::abort();
    return send( end.act( given ), out );
  }

private:
  /* The bytes of a term (Spec.pb): its kind, then its number in eight bytes most significant first,
     or its parts in order. Two terms, two strings, and no string the start of another's. */
  static void bytes_of( const Term& t, std::vector<unsigned char>& out ) noexcept
  {
    out.push_back( static_cast<unsigned char>( t.kind() ) );
    if ( t.kind() == Term::PUB || t.kind() == Term::SECRET ) {
      for ( uint64_t i = 0; i < 8; i++ )
        out.push_back( static_cast<unsigned char>( t.n() >> ( 8 * ( 7 - i ) ) ) );
      return;
    }
    int parts = t.kind() == Term::PAIR ? 2 : 3;
    for ( int i = 0; i < parts; i++ )
      bytes_of( t.part( i ), out );
  }

  /* The term whose bytes begin at `at` in b, and `at` moved past them; false if none does. */
  static bool term_of( const std::vector<unsigned char>& b, uint64_t& at, Term& t ) noexcept
  {
    if ( at >= b.size() )
      return false;
    unsigned char kind = b[at];
    at++;
    if ( kind == Term::PUB || kind == Term::SECRET ) {
      if ( b.size() - at < 8 )
        return false;
      uint64_t n = 0;
      for ( uint64_t i = 0; i < 8; i++ )
        n = ( n << 8 ) | b[at + i];
      at += 8;
      t = Term::make( static_cast<Term::Kind>( kind ), n );
      return true;
    }
    if ( kind != Term::PAIR && kind != Term::SEAL )
      return false;
    Term x[3];
    int parts = kind == Term::PAIR ? 2 : 3;
    for ( int i = 0; i < parts; i++ )
      if ( !term_of( b, at, x[i] ) )
        return false;
    t = Term::make( static_cast<Term::Kind>( kind ), x[0], x[1], x[2] );
    return true;
  }

  /* The payload p sealed under the nonce n, written as a frame into the start of `out`; gives its
     length, HEAD + bytes_of( p ).size() + TAG. Ends the process if out is shorter, or the library fails. */
  uint64_t seal( uint64_t n, const Term& p, subarray<unsigned char*> out ) const noexcept
  {
    std::vector<unsigned char> plain;
    bytes_of( p, plain );
    uint64_t len = HEAD + plain.size() + TAG;
    if ( out.size() < len )
      std::abort();
    for ( uint64_t i = 0; i < HEAD; i++ )
      out.set( i, static_cast<unsigned char>( n >> ( 8 * ( HEAD - 1 - i ) ) ) );
    if ( !a_.seal( n, subarray<const unsigned char*>( plain.data(), plain.size() ), out.sub( HEAD, plain.size() + TAG ) ) )
      std::abort();
    return len;
  }

  /* The frame `in`, opened: true, with its nonce n and payload p, if it is at least HEAD + TAG bytes,
     its bytes after the head open under the nonce its head reads as, and what they open to is, whole,
     the bytes of a term (term_of). Otherwise false, n 0 and p pub( 0 ). */
  bool open( subarray<const unsigned char*> in, uint64_t& n, Term& p ) const noexcept
  {
    n = 0;
    p = pub( 0 );
    if ( in.size() < HEAD + TAG )
      return false;
    uint64_t k = in.size() - HEAD - TAG;
    uint64_t m = 0;
    for ( uint64_t i = 0; i < HEAD; i++ )
      m = ( m << 8 ) | in.at( i );
    std::vector<unsigned char> plain( k );
    if ( !a_.open( m, in.sub( HEAD, k + TAG ), subarray<unsigned char*>( plain.data(), k ) ) )
      return false;
    uint64_t at = 0;
    Term q;
    if ( !term_of( plain, at, q ) || at != k )
      return false;
    n = m;
    p = q;
    return true;
  }

  /* What an end is handed of the bytes `in` (Spec.got): pair( pub( n ), p ) if they open, else pub( 0 ). */
  Term got( subarray<const unsigned char*> in ) const noexcept
  {
    uint64_t n = 0;
    Term p;
    return open( in, n, p ) ? pair( pub( n ), p ) : pub( 0 );
  }

  /* What an end gave back, sent (Frames.toSend): pair( pub( n ), p ) sealed as a frame; pub( m )
     nothing (0); anything else ends the process. */
  uint64_t send( const Term& t, subarray<unsigned char*> out ) const noexcept
  {
    if ( t.kind() == Term::PUB )
      return 0;
    if ( t.kind() != Term::PAIR || t.part( 0 ).kind() != Term::PUB )
      std::abort();
    return seal( t.part( 0 ).n(), t.part( 1 ), out );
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
