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
/* `plain` sealed under `key` and `nonce`. */
inline Term seal( const Term& key, const Term& nonce, const Term& plain ) noexcept
{
  return Term::make( Term::SEAL, key, nonce, plain );
}
/* Whether `t` was sealed under this key and nonce. */
inline bool opens( const Term& key, const Term& nonce, const Term& t ) noexcept
{
  return t.kind() == Term::SEAL && t.part( 0 ) == key && t.part( 1 ) == nonce;
}
/* What `t` was sealed from, if it was sealed under this key and nonce; otherwise pub( 0 ). As the
   cipher: nothing is opened without its key. */
inline Term opened( const Term& key, const Term& nonce, const Term& t ) noexcept
{
  return opens( key, nonce, t ) ? t.part( 2 ) : pub( 0 );
}
}
#endif
