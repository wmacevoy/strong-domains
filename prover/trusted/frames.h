/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */
/*
 * Strong::Frames: the one place an end's terms become the bytes it hands the network, and the bytes
 * it is handed become a term again, around a real AEAD cipher. Its meaning is prover/Frames.lean
 * (`Network.Frames`), read by a person once, as Network.lean is: `seal` is `Spec.frame` of what the
 * codec writes (`Spec.frames`), `open` is `Spec.opn`, `got` is `Spec.got`, and `take` and `act` are
 * `Frames.bytes`.
 * `Frames.is` and `Frames.reach` carry every claim proved of two ends' terms to every run of their
 * bytes. Adopted by the owner, 2026-12-15 (docs/QUEUE.md item 56, G4, superseded in part): no
 * adopter writes or reads these lines for itself. Its C++ has `take` and `act` alone (the rest is
 * private).
 *
 * AN END OVER IT never touches a frame's bytes. Each of its two steps is two methods: a const one
 * that says what the step gives back, and one that takes the step, giving back nothing:
 *     Strong::Term receive_gives( uint64_t from, const Strong::Term& got ) const   (or receive_gives( got ))
 *     void receive( uint64_t from, const Strong::Term& got )                       (or receive( got ))
 *     Strong::Term act_gives( const Strong::Term& given ) const
 *     void act( const Strong::Term& given )
 * The generator reads the step as the pair (exchange.py --frames): what the const one gives back of
 * the state before, and the state the other leaves; they need not agree on anything else. The
 * program hands every datagram to `take( end, from, in, out, len )` and every value its user gives to
 * `act( end, given, out, len )`, and sends the first `len` bytes of `out` when they give back true (0:
 * nothing to send). What a user gives is a value of its own, `Term::make( Term::SECRET, k )` with k at
 * least 1 (Network.given): anything else is refused. The end is handed `got`: `pair( pub( n ), p )`
 * when `in` is a frame that opens, its nonce n and payload p; `pub( 0 )` when not. It gives back
 * `pair( pub( n ), p )` to have p sealed under n and sent, or `pub( m )` to send nothing. It holds no
 * key and no handle: the key is in the binding, beneath. The generator reads the end as any end of
 * terms, refusing one that holds a handle or a byte window; the lint refuses a call of its `receive`
 * or `act` anywhere but here (the rule: an end's bytes only through Strong::Frames).
 *
 * ASK, THEN COMMIT (second review, 3 and 6). Every step asks first and changes the end last: the
 * frame is opened (the binding), the end asked what it gives back (const), the codec writes that
 * into `out` (does it fit?), and only when each has said yes is the end's step taken; then the
 * binding seals. So nothing is undone, the wrapper keeps no copy of the end, a refused step has
 * changed nothing of the end or of anything it shares, and a nonce once handed to the library is
 * never handed it again: the end has moved past it before the library sees it. A call made while
 * another of this wrapper is under way (reentered, from the codec or the binding) is refused; calls
 * from two threads are the program's to keep apart. `in`, `out` and `len` are the caller's, apart: no
 * two overlap, and none is the end's.
 *
 * A FRAME is the nonce, eight bytes most significant first (the head), then what the cipher seals,
 * under the key and that nonce, of the payload's bytes as THE CODEC writes them.
 *
 * THE CODEC, `C`, is the adopter's: its plaintext's own layout (fields, a fragment, ...). Its meaning
 * is `Spec.pe` and `Spec.pd`, written in Lean by the adopter, of which the codec's laws are proved
 * (`Frames.Laws.writes` and `.reads`: what is written is read back; what is read is what was written
 * of it, byte for byte, so bytes that are no payload's are refused). Its C++ is a domain the
 * generator reads (prooc.py: no memory error, each method const), and its model is proved to BE pe
 * and pd (`Frames.Codes`, Frames.lean; second review, 4), so that nothing of it is read by a person
 * but pe and pd. It is made by `C()` and has, each const noexcept:
 *     bool has( const Strong::Term& p )           whether p has bytes (pe p is some)
 *     uint64_t size( const Strong::Term& p )      their length, p having bytes
 *     void write( const Strong::Term& p, subarray<unsigned char*> out )
 *                                                 p's bytes, every one of out's, out being size( p ) bytes
 *     bool reads( subarray<const unsigned char*> in )   whether in is a payload's bytes (pd in is some)
 *     Strong::Term read( subarray<const unsigned char*> in )   that payload, when reads( in )
 * `Frames.Codes` asks these of every term whose numbers fit 64 bits (all a C++ term holds) and every
 * byte string. Its lengths are public (the K4 hides none): a codec whose length tells a secret tells it.
 * Sample: sample/frames/fields.h, two numbers then a fragment (proofs/FieldsPayloadProof.lean: its pe,
 * pd and laws, and its C++ proved to be them, as prove.sh owes of a pair saying `frames Fields`).
 *
 * THE BINDING, `A`, is the program's own binding of a library's AEAD, read by a person once per
 * library: it holds the key, and has
 *     static constexpr uint64_t TAG;   bytes the seal adds
 *     bool seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept;
 *         out.size() == plain.size() + TAG, and plain is out's first plain.size() bytes (sealed in
 *         place, as AEAD libraries allow: OpenSSL's EVP with in == out): writes the sealed bytes over
 *         them, true; false if the library fails (what it wrote is then wiped and never sent). It is
 *         handed each nonce once at most, rising. In place needs a mode and calls that allow exact
 *         overlap (an AEAD of a stream cipher, as GCM or ChaCha20-Poly1305, whose update writes as
 *         many bytes as it reads), read for the library once.
 *     Strong::Opened open( uint64_t n, subarray<const unsigned char*> in, subarray<unsigned char*> plain ) const noexcept;
 *         plain.size() + TAG == in.size(): Opened::YES and the payload written if in is what seal
 *         wrote of it under n; Opened::NO if it is not; Opened::FAILED if the library failed and
 *         cannot say (second review, 2): the step is then refused, the end not handed anything.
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
 * `got` pub( 0 ): nothing of them reaches it. `take` and `act` give back false when there is nothing to
 * send, and `len` is then as it was, and nothing of `out` is to be sent (what of it the call wrote is
 * wiped). Most such calls are REFUSED before the end is changed, the end as it was, no step: a user's
 * value that is not a secret atom; a datagram whose sealed bytes are longer than `out` (it opens into
 * `out`); the library failing to open; an end giving back what is neither `pair( pub( n ), p )` nor
 * `pub( m )`; a nonce not above every one sealed before, or the last (2^64 - 1); a payload the codec
 * writes no bytes of, or whose frame does not fit in `out`; a call while another is under way. A
 * refused step is no step: the world is as before it, a world the model has (`Frames.bytes` gives none
 * there, or the step is not in it). One is not refused: the library failing to SEAL, after the end took
 * the step (the nonce is spent). The step is taken and its frame lost, as the network may lose any
 * frame; the model has that frame sent (`Frames.bytes`), so it credits the network with a frame it
 * never had: what the network knows here is less than there. The program may hand the end the next
 * datagram, or end the link. A failed allocation (of a term, by the end or the codec) still ends the
 * process (term.h): it sends nothing more.
 *
 * NO COPY OF THE PLAINTEXT, and none of the end: it seals in the caller's `out` (the codec writes the
 * payload's bytes there, the binding seals them in place) and opens into the caller's `out` (wiped
 * once the codec has read them, before the end is asked anything). What remains is the end's: the
 * payload as a term, handed to it (Term's nodes are shared, an atom's number is in the term); an end
 * is of terms, so its payload is one, and term.h does not wipe a term it frees.
 *
 * Not a domain: it keeps a binding that holds a key.
 */
#ifndef STRONG_FRAMES_H
#define STRONG_FRAMES_H
#include <cstdint>

#include "subarray.h"
#include "term.h"

namespace Strong {

/* What a binding's open says (THE BINDING): opened, not what seal wrote, or the library failed. */
enum class Opened { YES, NO, FAILED };

template <class A, class C>
class Frames {
public:
  static constexpr uint64_t HEAD = 8;
  static constexpr uint64_t TAG = A::TAG;
  static_assert( TAG <= 4096, "a binding's TAG is at most 4096 bytes" );     /* so HEAD + TAG + k cannot wrap (codex-frames, 5) */

  explicit Frames( const A& a ) noexcept : a_( a ) {}

  /* The datagram `in`, from the address `from`, opened into `out` and handed to the end; what it
     gives back written into `out` as a frame, its length in `len` (0: nothing to send). False if
     nothing is to be sent (HOW IT FAILS). */
  template <class E>
  bool take( E& end, uint64_t from, subarray<const unsigned char*> in, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    Call call( busy_ );
    if ( !call.mine )
      return false;
    Term g;
    if ( !got( in, out, g ) )
      return false;
    Ready r;
    if ( !ready( gives( end, from, g, 0 ), out, r ) )
      return false;
    step( end, from, g, 0 );
    return seal( r, out, len );
  }

  /* What the end's user gives it, handed to the end; what it gives back sent, as `take`. */
  template <class E>
  bool act( E& end, const Term& given, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    Call call( busy_ );
    if ( !call.mine )
      return false;
    /* What a user gives is a value of its own the network does not know, as the model has it
       (Network.given i, secret( i + 1 )); anything else is refused: a public or made-up term
       handed here would be sealed as if it were secret (docs/reviews/2026-12-15-codex-frames.md, 1). */
    if ( given.kind() != Term::SECRET || given.n() == 0 )
      return false;
    Ready r;
    if ( !ready( static_cast<const E&>( end ).act_gives( given ), out, r ) )
      return false;
    end.act( given );
    return seal( r, out, len );
  }

private:
  /* One call of this wrapper at a time: one made while another is under way is refused (ASK, THEN
     COMMIT: a reentered call would take a step between another's ask and its commit). */
  struct Call {
    bool& busy;
    bool mine;
    explicit Call( bool& b ) noexcept : busy( b ), mine( !b ) { busy = true; }
    ~Call() { if ( mine ) busy = false; }
  };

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
     are longer than `out`, or the library failed to open them. */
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
    Opened o = a_.open( n, in.sub( HEAD, k + TAG ), plain );
    const C c;
    subarray<const unsigned char*> x( plain.data(), k );
    if ( o == Opened::YES && c.reads( x ) )
      g = pair( pub( n ), c.read( x ) );
    wipe( plain );
    return o != Opened::FAILED;
  }

  /* The ask of what the end gave back (Frames.toSend, Spec.frames): pair( pub( n ), p ) written at the
     start of `out` as its head and the payload's bytes, ready to seal (r: its nonce and length); pub( m )
     nothing (out not written). False (refused, out not written) for anything else, a nonce not above
     every one sealed before or the last, a payload the codec writes no bytes of, or a frame longer than out. */
  struct Ready {
    bool sends = false;
    uint64_t n = 0;
    uint64_t k = 0;
  };
  bool ready( const Term& t, subarray<unsigned char*> out, Ready& r ) const noexcept
  {
    if ( t.kind() == Term::PUB )
      return true;
    if ( t.kind() != Term::PAIR || t.part( 0 ).kind() != Term::PUB || out.size() < HEAD + TAG )
      return false;
    uint64_t n = t.part( 0 ).n();
    subarray<unsigned char*> room = out.sub( HEAD, out.size() - HEAD - TAG );
    const C c;
    if ( n == UINT64_MAX || n < next_ || !c.has( t.part( 1 ) ) || c.size( t.part( 1 ) ) > room.size() )
      return false;
    uint64_t k = c.size( t.part( 1 ) );
    /* the codec writes exactly its k bytes (`Frames.Codes`): nothing past them (second review, 1) */
    c.write( t.part( 1 ), room.sub( 0, k ) );
    for ( uint64_t i = 0; i < HEAD; i++ )
      out.set( i, static_cast<unsigned char>( n >> ( 8 * ( HEAD - 1 - i ) ) ) );
    r.sends = true;
    r.n = n;
    r.k = k;
    return true;
  }

  /* After the end's step: the frame `ready` wrote sealed in place, its length in len; nothing if it
     wrote none (len 0). False if the library fails: out wiped, the step's frame lost (HOW IT FAILS). */
  bool seal( const Ready& r, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    if ( !r.sends ) {
      len = 0;
      return true;
    }
    next_ = r.n + 1;
    subarray<unsigned char*> sealed = out.sub( HEAD, r.k + TAG );
    if ( !a_.seal( r.n, subarray<const unsigned char*>( sealed.data(), r.k ), sealed ) ) {
      wipe( out );
      return false;
    }
    len = HEAD + r.k + TAG;
    return true;
  }

  /* An end asked, and its step taken, of got from an address: by its methods of two arguments, or else of one. */
  template <class E>
  static auto gives( const E& e, uint64_t from, const Term& got, int ) noexcept -> decltype( e.receive_gives( from, got ) )
  {
    return e.receive_gives( from, got );
  }
  template <class E>
  static Term gives( const E& e, uint64_t, const Term& got, long ) noexcept
  {
    return e.receive_gives( got );
  }
  template <class E>
  static auto step( E& e, uint64_t from, const Term& got, int ) noexcept -> decltype( e.receive( from, got ) )
  {
    e.receive( from, got );
  }
  template <class E>
  static void step( E& e, uint64_t, const Term& got, long ) noexcept
  {
    e.receive( got );
  }
  A a_;
  mutable bool busy_ = false;
  mutable uint64_t next_ = 0;     /* every nonce below it handed to the binding (THE BINDING: once at most) */
};

}
#endif
