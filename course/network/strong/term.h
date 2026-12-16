/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */
/*
 * Strong::Term: what an end of an exchange sends, receives and seals, as the prover reads it
 * (strong-domains: REQ8/PRO-1 to REQ8/PRO-3; docs/PROPOSAL_protocol-claims.md). The generator reads
 * a Term as Network.Term (prover/Network.lean), and each function below as the function of the same
 * meaning there (Network.Ops): nothing else may be done to a Term. A sealed term is opened only by
 * `opens` and `opened` with the key and nonce it was sealed with: the perfect cipher.
 *
 * The bodies here are for running and for the comparison of model and C++: terms as trees. A program
 * whose terms are bytes (a real cipher, a real wire) gives these same declarations bodies of its own,
 * read by a person, and proves its codec as a domain (the proposal, steps 1 and 3).
 *
 * Not a domain: it keeps a pointer, as subarray does. Making a term allocates; a failed allocation
 * ends the process (each function is noexcept).
 */
#ifndef STRONG_TERM_H
#define STRONG_TERM_H
#include <cstdint>
#include <memory>
namespace Strong {
class Term {
public:
  enum Kind : uint8_t { PUB, SECRET, PAIR, SEAL };
  Term() noexcept : kind_( PUB ), n_( 0 ) {}
  Kind kind() const noexcept { return kind_; }
  uint64_t n() const noexcept { return n_; }
  const Term& part( int i ) const noexcept;
  static Term make( Kind k, uint64_t n ) noexcept { Term t; t.kind_ = k; t.n_ = n; return t; }
  static Term make( Kind k, const Term& a, const Term& b, const Term& c ) noexcept;
  bool operator==( const Term& o ) const noexcept
  {
    if ( kind_ != o.kind_ || n_ != o.n_ ) return false;
    if ( kind_ == PUB || kind_ == SECRET ) return true;
    int k = kind_ == PAIR ? 2 : 3;
    for ( int i = 0; i < k; i++ ) if ( !( part( i ) == o.part( i ) ) ) return false;
    return true;
  }
private:
  struct Parts;
  Kind kind_;
  uint64_t n_;
  std::shared_ptr<const Parts> parts_;
};
struct Term::Parts { Term at[3]; };
inline const Term& Term::part( int i ) const noexcept { return parts_->at[i]; }
inline Term Term::make( Kind k, const Term& a, const Term& b, const Term& c ) noexcept
{
  Term t; t.kind_ = k; t.parts_ = std::make_shared<const Parts>( Parts{ { a, b, c } } ); return t;
}

/* What anyone may know: a number. */
inline Term pub( uint64_t n ) noexcept { return Term::make( Term::PUB, n ); }
/* The key the two ends share from the start, and that no one else has. */
inline Term key() noexcept { return Term::make( Term::SECRET, 0 ); }
inline Term pair( const Term& a, const Term& b ) noexcept { return Term::make( Term::PAIR, a, b, Term() ); }
/* The parts of a pair; of anything else, itself. */
inline Term first( const Term& t ) noexcept { return t.kind() == Term::PAIR ? t.part( 0 ) : t; }
inline Term second( const Term& t ) noexcept { return t.kind() == Term::PAIR ? t.part( 1 ) : t; }
inline bool is_pub( const Term& t ) noexcept { return t.kind() == Term::PUB; }
/* The number of a public term; of anything else, 0. */
inline uint64_t number( const Term& t ) noexcept { return t.kind() == Term::PUB ? t.n() : 0; }
/* A user's value k (Network.given): never the key, so secret( 0 ) is pub( 0 ). A codec's alone (an
   adopter's frame codec, frames.h): exchange.py refuses an end, or a part of one, calling it or secret_number. */
inline Term secret( uint64_t k ) noexcept { return k == 0 ? pub( 0 ) : Term::make( Term::SECRET, k ); }
inline bool is_pair( const Term& t ) noexcept { return t.kind() == Term::PAIR; }
/* Whether t is a user's value (not the key). */
inline bool is_secret( const Term& t ) noexcept { return t.kind() == Term::SECRET && t.n() != 0; }
/* The number of a user's value; of anything else, 0. */
inline uint64_t secret_number( const Term& t ) noexcept { return is_secret( t ) ? t.n() : 0; }
/* What may be a seal's key and nonce (Network.Ops.sealable): the nonce a public term, the key the key
   or a public term; never a user's value, so no comparison of opens() is of two users' values. Not an
   end's to call (the generator does not read it). */
inline bool sealable( const Term& key, const Term& nonce ) noexcept
{
  return nonce.kind() == Term::PUB && ( key.kind() == Term::PUB || ( key.kind() == Term::SECRET && key.n() == 0 ) );
}
/* `plain` sealed under `key` and `nonce`; pub( 0 ) if they may not be (sealable). */
inline Term seal( const Term& key, const Term& nonce, const Term& plain ) noexcept
{
  return sealable( key, nonce ) ? Term::make( Term::SEAL, key, nonce, plain ) : pub( 0 );
}
/* Whether `t` was sealed under this key and nonce, which may be (sealable). */
inline bool opens( const Term& key, const Term& nonce, const Term& t ) noexcept
{
  return sealable( key, nonce ) && t.kind() == Term::SEAL && t.part( 0 ) == key && t.part( 1 ) == nonce;
}
/* What `t` was sealed from, if it was sealed under this key and nonce; otherwise pub( 0 ). As the
   cipher: nothing is opened without its key. */
inline Term opened( const Term& key, const Term& nonce, const Term& t ) noexcept
{
  return opens( key, nonce, t ) ? t.part( 2 ) : pub( 0 );
}
/* A handle of the cipher (docs/QUEUE.md item 56, G4): the key the two ends share, which an end that
   holds a handle reaches only by sealing and opening with it. The generator holds it to that, not C++:
   `key()` and Term's own (`part`, `kind`, `n`, `make`) stay public, for the claims and model/runs.h,
   and the generator refuses Term's own in every end, and `key()` in one that holds a handle. No claim
   rests on this (the model reads `key()` as the key wherever it is called); it keeps an end to what a
   library's cipher would let it do. An end keeps one as a field, made by `Cipher()` in its constructor, and does nothing
   to it but seal and open with it, in place, a term it lends for the call (a local or a parameter
   of its own): `cipher.seal( nonce, body );` and `bool ok = cipher.open( nonce, body );`. It is never
   sent, paired, compared (but as a field of its end compared whole), copied or given back: the
   generator refuses anything else done to one. The model reads a handle as the key it holds, and its two methods as Network.Ops: as the perfect
   cipher, what is sealed under the key with the nonce pub( nonce ) is opened only so. A program
   whose cipher is a library's gives these declarations bodies of its own, read by a person. */
class Cipher {
public:
  Cipher() noexcept : key_( key() ) {}
  /* `body`, lent: sealed in place under the key and the nonce pub( nonce ). */
  void seal( uint64_t nonce, Term& body ) const noexcept { body = Strong::seal( key_, pub( nonce ), body ); }
  /* `body`, lent: if it was sealed under the key and the nonce pub( nonce ), opened in place, and
     true; else left as it was, and false. */
  bool open( uint64_t nonce, Term& body ) const noexcept
  {
    if ( !opens( key_, pub( nonce ), body ) ) return false;
    body = opened( key_, pub( nonce ), body );
    return true;
  }
  /* Two handles are one when they hold one key: so that an end holding one may be compared whole, its
     `operator==` `= default` (docs/QUEUE.md item 56, G5). An end's own code compares none. */
  bool operator==( const Cipher& o ) const noexcept { return key_ == o.key_; }
private:
  Term key_;
};
}
#endif
