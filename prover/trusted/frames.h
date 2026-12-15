/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */
/*
 * Strong::Frames: the one place an end's terms are handed to the bytes the program sends, and the
 * bytes it is handed are handed back as a term, through the adopter's FRAME CODEC. Its meaning is
 * prover/Frames.lean (`Network.Frames`), read by a person once, as Network.lean is: `take` and `act`
 * are `Frames.bytes`, `got` is `Spec.got`, and what the codec seals is `Spec.frames`.
 * `Frames.is` and `Frames.reach` carry every claim proved of two ends' terms to every run of their
 * bytes. Adopted by the owner, 2026-12-15 (docs/QUEUE.md item 56, G4, superseded in part).
 *
 * THE BYTES ARE OPAQUE (round 7, the owner, 2026-12-15). Nothing here reads or writes a byte of a
 * frame: it hands the codec windows, wipes them, and checks the length the codec gives fits. The codec
 * is the adopter's (below).
 *
 * AN END OVER IT never touches a frame's bytes. Each of its two steps is two methods: a const one
 * that says what the step gives back, and one that takes the step, giving back nothing:
 *     Strong::Term receive_gives( uint64_t from, const Strong::Term& got ) const   (or receive_gives( got ))
 *     void receive( uint64_t from, const Strong::Term& got )                       (or receive( got ))
 *     Strong::Term act_gives( const Strong::Term& given ) const
 *     void act( const Strong::Term& given )
 * The generator reads the step as the pair (exchange.py --frames). The program hands every datagram to
 * `take( end, from, in, out, len )` and every value its user gives to `act( end, given, out, len )`,
 * and sends the first `len` bytes of `out` when they give back true (0: nothing to send). What a user
 * gives is a value of its own, `Term::make( Term::SECRET, k )` with k at least 1 (Network.given):
 * anything else is refused. The end is handed `got`: `pair( pub( n ), p )` when the codec opens `in`
 * to the nonce n and payload p; `pub( 0 )` when it does not. It gives back `pair( pub( n ), p )` to
 * have p sealed under n and sent, or `pub( m )` to send nothing. It holds no key and no handle. The
 * lint refuses a call of its `receive` or `act` anywhere but here.
 *
 * ASK, SEAL, THEN COMMIT. Every step changes the end last: the codec opens the frame, the end is asked
 * what it gives back (const), the codec seals that into `out`, and only when each has said yes is the
 * end's step taken. So nothing is undone, the wrapper keeps no copy of the end, and a refused step has
 * changed nothing of the end. The codec is handed nonces only rising (a nonce not above every one
 * handed to it before, or 2^64 - 1, is refused), so never one twice, even when it fails. A CODEC THAT
 * FAILS TO SEAL ENDS THE LINK: whether its library used the nonce is unknown, so from then on every
 * `take` and `act` is refused, and `ended()` says so; the program lets the wrapper go and never lends
 * that codec (its key) again. A call made while another of this wrapper is under way (reentered, from
 * the codec) is refused; calls from two threads are the program's to keep apart. `in`, `out` and `len` are the
 * caller's, apart: no two overlap, and none is the end's.
 *
 * THE FRAME CODEC, `C`, is the adopter's: its head, its plaintext's layout and its cipher's binding,
 * holding the key. Its meaning is a `Frames.Spec` (`frame`, `opn`) keeping `Frames.Laws` (a frame it
 * wrote opens to what it sealed), and that its C++ is that Spec is the adopter's to prove or assume, as
 * any part of its program (sample: sample/frames/framing.h). It is LENT, not copied (it holds the key: no
 * copy of it is made here): the program owns it, it outlives the wrapper, and it is lent to this wrapper
 * alone, ever, never to a second, even once this one is gone or ended, whose nonces would start again
 * under the same key (a precondition, named in THE ONE K4: one codec, one wrapper). A temporary is
 * refused (it would be gone first). It has, const noexcept:
 *     bool seal( uint64_t n, const Strong::Term& p, subarray<unsigned char*> out, uint64_t& len )
 *         the frame of the nonce n and the payload p (`Spec.frame`) written at the start of out, its
 *         length in len, and true; false if it writes none (`frame` none, out too short, the library
 *         failing). It is handed each nonce once at most, rising.
 *     Strong::Opened open( subarray<const unsigned char*> in, subarray<unsigned char*> scratch, uint64_t& n, Strong::Term& p )
 *         YES, with n and p, if `in` is a frame that opens (`Spec.opn`); NO if it is not; FAILED if
 *         the library failed and cannot say: the step is then refused. It may write plaintext into
 *         scratch (out), which is wiped before the end is asked anything.
 * And THE ONE K4 (Frames.lean's head, `Frames.Reach`), of the codec, in two halves: the network can hand
 * an end bytes that open only if it knows the sealed term they are read as (delivery: no forgery); and
 * nothing anyone computes from the frames sent tells more than the network knows of their terms
 * (confidentiality). Of one key, held by one codec, used by one wrapper for one pair of ends in one
 * session, never again: the codec lent to one wrapper in its life. Lengths are the codec's: that they
 * tell nothing of a user's value is a K4 the adopter names of it (`Frames.Hides`, Sound.lean). Timing is not modelled.
 *
 * HOW IT FAILS. Handed bytes the codec does not open, the end is handed `got` pub( 0 ): nothing of them
 * reaches it. `take` and `act` give back true and `len` 0 when the step is taken and there is nothing to
 * send; false when the step is REFUSED, `len` then as it was and nothing of `out` to be sent (it is
 * wiped). Every refusal comes before the end is changed: a
 * user's value that is not a secret atom; the codec failing to open or to seal; an end giving back what
 * is neither `pair( pub( n ), p )` nor `pub( m )`; a nonce not above every one handed to the codec, or
 * the last; a call while another is under way; any call once the codec has failed to seal (ended). A
 * refused step is no step: the world is as before it, a world the model has. A failed allocation (of a term, by the end or the codec) ends the process
 * (term.h): it sends nothing more.
 *
 * NO COPY OF THE PLAINTEXT, and none of the end, here: the codec seals into the caller's `out` and opens
 * into it, wiped once opened. The payload, as a term, is the end's (term.h does not wipe a term).
 *
 * Not a domain: it keeps a codec that holds a key.
 */
#ifndef STRONG_FRAMES_H
#define STRONG_FRAMES_H
#include <cstdint>

#include "subarray.h"
#include "term.h"

namespace Strong {

/* What a codec's open says (THE FRAME CODEC): opened, not a frame that opens, or the library failed. */
enum class Opened { YES, NO, FAILED };

template <class C>
class Frames {
public:
  /* The codec lent, for the wrapper's life: kept by reference, never copied (THE FRAME CODEC). */
  explicit Frames( const C& c ) noexcept : c_( c ) {}
  Frames( const C&& ) = delete;
  /* Not copied: "never one nonce twice" is of one wrapper (round 7 review, N2). */
  Frames( const Frames& ) = delete;
  Frames& operator=( const Frames& ) = delete;

  /* The datagram `in`, from the address `from`, opened and handed to the end; what it gives back sealed
     into `out`, its length in `len` (0: nothing to send). False if the step is refused (HOW IT FAILS). */
  template <class E>
  bool take( E& end, uint64_t from, subarray<const unsigned char*> in, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    Call call( busy_ );
    if ( !call.mine || ended_ )
      return false;
    uint64_t n = 0;
    Term p;
    Opened o = c_.open( in, out, n, p );
    wipe( out );
    if ( o == Opened::FAILED )
      return false;
    Term g = o == Opened::YES ? pair( pub( n ), p ) : pub( 0 );
    uint64_t k = 0;
    if ( !sealed( gives( end, from, g, 0 ), out, k ) )
      return false;
    step( end, from, g, 0 );
    len = k;
    return true;
  }

  /* What the end's user gives it, handed to the end; what it gives back sent, as `take`. */
  template <class E>
  bool act( E& end, const Term& given, subarray<unsigned char*> out, uint64_t& len ) const noexcept
  {
    Call call( busy_ );
    if ( !call.mine || ended_ )
      return false;
    /* What a user gives is a value of its own the network does not know, as the model has it
       (Network.given i, secret( i + 1 )); anything else is refused (docs/reviews/2026-12-15-codex-frames.md, 1). */
    if ( given.kind() != Term::SECRET || given.n() == 0 )
      return false;
    uint64_t k = 0;
    if ( !sealed( static_cast<const E&>( end ).act_gives( given ), out, k ) )
      return false;
    end.act( given );
    len = k;
    return true;
  }

  /* True once the codec has failed to seal: every step refused from then on (A CODEC THAT FAILS TO SEAL ENDS THE LINK). */
  bool ended() const noexcept { return ended_; }

private:
  /* One call of this wrapper at a time: one made while another is under way is refused (a reentered
     call would take a step between another's ask and its commit). */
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

  /* What the end gave back, sealed (Frames.toSend, Spec.frames): pair( pub( n ), p ) by the codec into
     `out`, its length in k; pub( m ) nothing (k 0, out not written). False (refused, out wiped) for
     anything else, a nonce not above every one handed to the codec or the last, or the codec failing. */
  bool sealed( const Term& t, subarray<unsigned char*> out, uint64_t& k ) const noexcept
  {
    if ( t.kind() == Term::PUB )
      return true;
    if ( t.kind() != Term::PAIR || t.part( 0 ).kind() != Term::PUB )
      return false;
    uint64_t n = t.part( 0 ).n();
    if ( n == UINT64_MAX || n < next_ )
      return false;
    next_ = n + 1;      /* before the codec has it: never handed it again, whatever it does */
    /* an empty frame is refused: `len` 0 means nothing sent, and the model would have it sent (round 7 review, N1) */
    if ( !c_.seal( n, t.part( 1 ), out, k ) || k == 0 || k > out.size() ) {
      wipe( out );
      ended_ = true;     /* the nonce may be the library's now: the link ends */
      return false;
    }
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
  const C& c_;
  mutable bool busy_ = false;
  mutable bool ended_ = false;
  mutable uint64_t next_ = 0;     /* every nonce below it handed to the codec (once at most) */
};

}
#endif
