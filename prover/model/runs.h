/*
  What is claimed of an exchange of two ends, written as a test that cannot be run (strong-domains
  REQ8/PRO-1 to REQ8/PRO-3; model/forall.h says how a claims file is read; exchange_claims.py reads
  one of these). A claim here looks like the test a person would write if a machine could make every
  run the network can make of the two ends:

      CLAIM( name )
      {
        for ( const Run<A, B>& w : runs<A, B>() ) {           every run there is, in turn
          HOLDS( !w.knows( Strong::key() ) );                 and at each, this holds
        }
      }

  A run is the network's (prover/Network.lean, Network.Reach): from the two ends as each is made,
  any number of steps, each chosen by the network: it hands either end anything it can make of what
  it has seen, from any address it likes (to an end whose receive takes one, `receive( uint64_t from,
  const Strong::Term& got )`), at any time, as often as it likes, or nothing; and either end's user
  hands it a value of its own, which the network does not know. What a run has, a claim may ask:

    w.a(), w.b()            each end, as the run left it (a copy: what is done to it is done to the copy)
    w.knows( t )            the network can make t, of all it has seen (Network.Knows)
    w.known()               every term the network can make, of all it has seen: read only in a
                            loop over it, `for ( const Strong::Term& t : w.known() )`, ∀ t,
                            Network.Knows w.seen t → ... (docs/QUEUE.md item 56, G12)
    w.sealed_once( k )      no two different terms were sealed under k with one nonce, anywhere in
                            what it has seen (Network.SealedOnce)
    w.seen()                every term either end has sent
    w.handed_a(), w.handed_b()   every term the network has handed that end
    w.given_a(), w.given_b()     every value that end's user has handed it
    has( list, t )          t is one of the list

  and, in a run's loop or outside one: an end made (`A x;`) or copied (`A x = w.a();`), its methods
  called (`x.receive( t );`, `const Strong::Term m = x.act( t );`), a loop over one of the lists
  above (`for ( const Strong::Term& t : w.handed_b() )`) or over all<T>(), and HOLDS. A call of a
  method says, as in any claim, that it ends with no memory error: that too is proved.

  RUN SMALL. Compiled with PROOC_RUN, runs<A, B>() makes every run of up to PROOC_STEPS steps in
  which the network hands an end only what has been sent, or pub( 0 ), from the address that is the
  step's number from 1, and each user gives one of two values: a test, at small bounds, of what is
  claimed. It does not make the network's own
  forgeries, which the proof does; a run that passes shows only the runs it made. And w.known() is
  what the network has taken apart and opened of what it has seen, pub( 0 ), and each pair of two of
  those: not the seals it could make, nor deeper terms, which the proof does.
*/
#pragma once
#include <cstddef>
#include <cstdint>
#include <vector>

#include "../trusted/term.h"

/* t is one of the list. */
inline bool has( const std::vector<Strong::Term>& list, const Strong::Term& t )
{
  for ( const Strong::Term& x : list ) {
    if ( x == t ) {
      return true;
    }
  }
  return false;
}

#ifdef PROOC_RUN
/* How many steps a run made small has, at most. */
static const int PROOC_STEPS = 4;

/* An end handed t from an address: by its receive of two arguments, or else of one. */
template <class E>
auto hand_( E& e, uint64_t from, const Strong::Term& t, int ) -> decltype( e.receive( from, t ) )
{
  return e.receive( from, t );
}
template <class E>
auto hand_( E& e, uint64_t, const Strong::Term& t, long ) -> decltype( e.receive( t ) )
{
  return e.receive( t );
}
#ifndef PROOC_FRAMED
template <class E>
Strong::Term hand( E& e, uint64_t from, const Strong::Term& t, int ) { return hand_( e, from, t, 0 ); }
template <class E>
Strong::Term act( E& e, const Strong::Term& given ) { return e.act( given ); }
#else
/* Ends over Strong::Frames (prove.sh: from/A_B says `frames P`), as Network.Frames.terms: handed a
   term unframed (`unframe`), what each gives back (its `receive_gives` or `act_gives`, asked before
   its step) sealed under the key (`toSend`). Nothing sent
   (`pub( m )` given back) adds nothing to what the network has seen, as in the model; a step whose end
   gives back what is neither form does not happen (the C++ ends the process, the model's step is
   none): that branch is not made (docs/reviews/2026-12-15-codex-frames.md, 8). A claim that calls an
   end's `receive` itself hands it a term as it is, not unframed. */
struct Unsent {};
inline Strong::Term unframe( const Strong::Term& t )
{
  const Strong::Term n = Strong::first( t ), s = Strong::second( t );
  if ( t.kind() == Strong::Term::PAIR && Strong::is_pub( n ) && s.kind() == Strong::Term::SEAL && s.part( 0 ) == Strong::key()
       && s.part( 1 ) == n ) {
    return Strong::pair( n, s.part( 2 ) );
  }
  return Strong::pub( 0 );
}
inline Strong::Term sealed( const Strong::Term& t )
{
  if ( Strong::is_pub( t ) ) {
    return Strong::pub( 0 );
  }
  if ( t.kind() != Strong::Term::PAIR || !Strong::is_pub( Strong::first( t ) ) ) {
    throw Unsent();
  }
  return Strong::pair( Strong::first( t ), Strong::seal( Strong::key(), Strong::first( t ), Strong::second( t ) ) );
}
/* Ask, then commit (trusted/frames.h): what the end gives back asked of it first (const), then its
   step taken. */
template <class E>
auto gives_( const E& e, uint64_t from, const Strong::Term& t, int ) -> decltype( e.receive_gives( from, t ) )
{
  return e.receive_gives( from, t );
}
template <class E>
Strong::Term gives_( const E& e, uint64_t, const Strong::Term& t, long )
{
  return e.receive_gives( t );
}
template <class E>
Strong::Term hand( E& e, uint64_t from, const Strong::Term& t, int )
{
  const Strong::Term u = unframe( t );
  const Strong::Term s = sealed( gives_( e, from, u, 0 ) );
  hand_( e, from, u, 0 );
  return s;
}
template <class E>
Strong::Term act( E& e, const Strong::Term& given )
{
  const Strong::Term s = sealed( static_cast<const E&>( e ).act_gives( given ) );
  e.act( given );
  return s;
}
#endif
#endif

template <class A, class B>
class Run
{
public:
  A a() const { return a_; }
  B b() const { return b_; }
  const std::vector<Strong::Term>& seen() const { return seen_; }
  const std::vector<Strong::Term>& handed_a() const { return handed_a_; }
  const std::vector<Strong::Term>& handed_b() const { return handed_b_; }
  const std::vector<Strong::Term>& given_a() const { return given_a_; }
  const std::vector<Strong::Term>& given_b() const { return given_b_; }

  /* Run small: whether t is made by pairing and sealing of what the network has taken apart and
     opened (analysed). */
  bool knows( const Strong::Term& t ) const { return made( analysed(), t ); }

  /* Run small: what the network has taken apart and opened, pub( 0 ), and each pair of two of those
     (a bound: every term the network can make has no end). */
  std::vector<Strong::Term> known() const
  {
    std::vector<Strong::Term> k = analysed();
    add( k, Strong::pub( 0 ) );
    const size_t n = k.size();
    for ( size_t i = 0; i < n; i++ ) {
      for ( size_t j = 0; j < n; j++ ) {
        add( k, Strong::pair( k[i], k[j] ) );
      }
    }
    return k;
  }

  /* Run small: what the network has taken apart and opened of what it has seen: as Network.Knows,
     whose `nonce` gives every seal's nonce, and `twice` the key of two different terms sealed under
     it with one nonce. */
  std::vector<Strong::Term> analysed() const
  {
    std::vector<Strong::Term> k = seen_;
    for ( bool more = true; more; ) {
      more = false;
      for ( size_t i = 0; i < k.size(); i++ ) {
        const Strong::Term x = k[i];
        if ( x.kind() == Strong::Term::PAIR ) {
          more = add( k, x.part( 0 ) ) || more;
          more = add( k, x.part( 1 ) ) || more;
        }
        if ( x.kind() == Strong::Term::SEAL ) {
          more = add( k, x.part( 1 ) ) || more; /* Network.Knows.nonce */
        }
        if ( x.kind() == Strong::Term::SEAL && made( k, x.part( 0 ) ) ) {
          more = add( k, x.part( 2 ) ) || more;
        }
        for ( size_t j = 0; j < k.size(); j++ ) {
          const Strong::Term y = k[j];
          if ( x.kind() == Strong::Term::SEAL && y.kind() == Strong::Term::SEAL && x.part( 0 ) == y.part( 0 )
               && x.part( 1 ) == y.part( 1 ) && !( x.part( 2 ) == y.part( 2 ) ) ) {
            more = add( k, x.part( 0 ) ) || more;
          }
        }
      }
    }
    return k;
  }

  bool sealed_once( const Strong::Term& key ) const
  {
    std::vector<Strong::Term> parts;
    for ( const Strong::Term& s : seen_ ) {
      all_parts( parts, s );
    }
    for ( const Strong::Term& x : parts ) {
      for ( const Strong::Term& y : parts ) {
        if ( x.kind() == Strong::Term::SEAL && y.kind() == Strong::Term::SEAL && x.part( 0 ) == key
             && y.part( 0 ) == key && x.part( 1 ) == y.part( 1 ) && !( x.part( 2 ) == y.part( 2 ) ) ) {
          return false;
        }
      }
    }
    return true;
  }

  Run( const A& a, const B& b ) : a_( a ), b_( b ) {}
  A a_;
  B b_;
  std::vector<Strong::Term> seen_, handed_a_, handed_b_, given_a_, given_b_;

private:
  static bool add( std::vector<Strong::Term>& k, const Strong::Term& t )
  {
    if ( has( k, t ) ) {
      return false;
    }
    k.push_back( t );
    return true;
  }
  static bool made( const std::vector<Strong::Term>& k, const Strong::Term& t )
  {
    if ( has( k, t ) || t.kind() == Strong::Term::PUB ) {
      return true;
    }
    if ( t.kind() == Strong::Term::PAIR ) {
      return made( k, t.part( 0 ) ) && made( k, t.part( 1 ) );
    }
    if ( t.kind() == Strong::Term::SEAL ) {
      return made( k, t.part( 0 ) ) && made( k, t.part( 1 ) ) && made( k, t.part( 2 ) );
    }
    return false;
  }
  static void all_parts( std::vector<Strong::Term>& parts, const Strong::Term& t )
  {
    parts.push_back( t );
    const int n = t.kind() == Strong::Term::PAIR ? 2 : t.kind() == Strong::Term::SEAL ? 3 : 0;
    for ( int i = 0; i < n; i++ ) {
      all_parts( parts, t.part( i ) );
    }
  }
};

#ifndef PROOC_RUN
/* Every run there is. Nobody steps through it: it is read (exchange_claims.py). */
template <class A, class B>
class runs
{
public:
  const Run<A, B>* begin() const { return nullptr; }
  const Run<A, B>* end() const { return nullptr; }
};
#else
template <class A, class B>
class runs
{
public:
  runs()
  {
    std::vector<Run<A, B> > now;
    now.push_back( Run<A, B>( A(), B() ) );
    made.insert( made.end(), now.begin(), now.end() );
    for ( int round = 0; round < PROOC_STEPS; round++ ) {
      std::vector<Run<A, B> > next;
      for ( const Run<A, B>& w : now ) {
        for ( uint64_t i = 0; i < 2; i++ ) {
          const Strong::Term given = Strong::Term::make( Strong::Term::SECRET, i + 1 ); /* Network.given i */
          step( next, w, [&]( Run<A, B>& x ) { add( x.seen_, act( x.a_, given ) ); x.given_a_.push_back( given ); } );
          step( next, w, [&]( Run<A, B>& y ) { add( y.seen_, act( y.b_, given ) ); y.given_b_.push_back( given ); } );
        }
        std::vector<Strong::Term> handed = w.seen_;
        handed.push_back( Strong::pub( 0 ) );
        for ( size_t k = 0; k < handed.size(); k++ ) {
          if ( has( std::vector<Strong::Term>( handed.begin(), handed.begin() + k ), handed[k] ) ) {
            continue; /* each term once */
          }
          const uint64_t from = round + 1;
          step( next, w, [&]( Run<A, B>& x ) { add( x.seen_, hand( x.a_, from, handed[k], 0 ) ); x.handed_a_.push_back( handed[k] ); } );
          step( next, w, [&]( Run<A, B>& y ) { add( y.seen_, hand( y.b_, from, handed[k], 0 ) ); y.handed_b_.push_back( handed[k] ); } );
        }
      }
      made.insert( made.end(), next.begin(), next.end() );
      now = next;
    }
  }
  typename std::vector<Run<A, B> >::const_iterator begin() const { return made.begin(); }
  typename std::vector<Run<A, B> >::const_iterator end() const { return made.end(); }

private:
  static void add( std::vector<Strong::Term>& seen, const Strong::Term& t )
  {
#ifdef PROOC_FRAMED
    if ( Strong::is_pub( t ) ) {
      return; /* an end over the wrapper sent nothing: a frame is never pub( m ) */
    }
#endif
    seen.push_back( t );
  }
  /* One step of x, made if it happens (an end over the wrapper may give back what is not sent). */
  template <class F>
  static void step( std::vector<Run<A, B> >& next, Run<A, B> x, F f )
  {
#ifdef PROOC_FRAMED
    try {
      f( x );
    } catch ( const Unsent& ) {
      return;
    }
#else
    f( x );
#endif
    next.push_back( x );
  }
  std::vector<Run<A, B> > made;
};
#endif
