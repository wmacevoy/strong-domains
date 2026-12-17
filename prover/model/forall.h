/*
  A claim written as a test that cannot be run.

  A claim here looks like the test a person would write if a machine could run it:

      CLAIM( name )
      {
        for ( uint32_t limit : all<uint32_t>() ) {            every uint32_t there is, in turn
          ...
          HOLDS( condition );                                 and at each, this holds
        }
      }

  It is C++, and it compiles: so every name and type in it is checked by the compiler, against the
  class itself. It could even be run: all<T>() does step through every value of T, and
  all<T>( a, b ) through every one from a to b, both included. But two such loops of 32 bits, one
  inside the other, are 2^64 rounds. Nobody runs it. It is read (claims.py), as it would run:

    - `for ( T x : all<T>() )` says "for every x of T";
    - `HOLDS( condition )` says what must be shown to hold there, every time;
    - a call of a method says that it ends, and reads and writes nothing outside what it is
      given: that too must be shown, for the call to stand in a proof;
    - what stands in a loop is done to whatever the rounds before left. A round knows of the
      rounds before only this: the class's own invariant, and what the loop's last HOLDS say
      without naming the loop's own variable (those are true when the next round begins). So
      what a later round rests on is written, as a HOLDS at the end of the loop.

  If every statement the prover makes of this is proved, then every HOLDS would hold in every
  round, were it run. So a person audits what is claimed by reading a test, in the language of
  the class, and need read nothing else. This header only makes the text compile.

  all<float> leaves out what is not a number, and the infinities: there is none from a to b when
  a and b are finite. That is why a claim says its bounds.

  RUN SMALL. Compiled with PROOC_RUN, the same file is a test that can be run, at small bounds:
  each all<T>() of whole numbers steps through its first PROOC_EDGE values, then up to PROOC_MIDDLE
  values between, drawn from a fixed seed (PROOC_SEED) and in order (fewer in a loop inside another,
  none in a third: so a falsehood in the middle of a range, which the ends cannot see, is tried, and
  the same each run), then its last PROOC_EDGE; and each every_bytes() through a fixed, seeded sample (the short sequences of a few edge bytes,
  then a few of each length). HOLDS then says which one is false, and where, and the run ends with
  a failure. prove.sh runs it, with the byte view checked and under the sanitizers, before anything
  is proved: so a claim that is false is found in a second, and what claims.py makes of the file,
  which nothing else runs, is set against what the file does when it runs. A run that passes shows
  only the values it ran; it proves nothing.
*/
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <new>
#include <type_traits>
#include <vector>

#ifdef PROOC_RUN
/* How many values at each end of a loop over whole numbers a run takes; and between them, in a loop
   inside none, one, or two others, how many drawn from the seed (docs/QUEUE.md item 69). */
static const unsigned long long PROOC_EDGE = 8;
static const unsigned long long PROOC_MIDDLE[] = { 1024, 32, 0 };
static const unsigned long long PROOC_SEED = 0x69c0ffee69c0ffeeULL;
inline int& prooc_depth()       /* how many loops over whole numbers are running, this one among them */
{
  static int depth = 0;
  return depth;
}
#endif

template <typename T, typename = void>
class all
{
public:
  all() : first( std::numeric_limits<T>::lowest() ), last( std::numeric_limits<T>::max() ) {}
  all( T from, T to ) : first( from ), last( to ) {}

  class at
  {
  public:
    at( T v, bool p ) : value( v ), past( p ) {}
    T operator*() const { return value; }
    at& operator++()
    {
      if ( value == last_of ) {
        past = true;
#ifdef PROOC_RUN
        if ( counted ) {
          prooc_depth() = prooc_depth() - 1;
          counted = false;
        }
#endif
        return *this;
      }
#ifdef PROOC_RUN
      if constexpr ( std::is_integral<T>::value && !std::is_same<T, bool>::value ) {
        typedef typename std::make_unsigned<T>::type U;
        taken = taken + 1;
        if ( taken == PROOC_EDGE && !middle.empty() ) {
          value = static_cast<T>( middle.back() ); /* the middle values, from the seed */
          middle.pop_back();
          taken = taken - 1;
          return *this;
        }
        const U left = static_cast<U>( static_cast<U>( last_of ) - static_cast<U>( value ) );
        if ( taken == PROOC_EDGE && left > PROOC_EDGE ) {
          value = static_cast<T>( static_cast<U>( last_of ) - static_cast<U>( PROOC_EDGE - 1 ) ); /* the last values */
          return *this;
        }
      }
#endif
      value = next( value );
      return *this;
    }
    bool operator!=( const at& other ) const { return past != other.past; }
    T last_of;

  private:
    static T next( T v )
    {
      if constexpr ( std::is_floating_point<T>::value ) {
        return std::nextafter( v, std::numeric_limits<T>::infinity() );
      } else {
        return static_cast<T>( v + 1 );
      }
    }
    T value;
    bool past;
#ifdef PROOC_RUN
    unsigned long long taken = 0;

  public:
    bool counted = false;
    std::vector<unsigned long long> middle; /* still to run, the next last */
    /* Between the first PROOC_EDGE from `from` and the last PROOC_EDGE to `to`, PROOC_MIDDLE[ depth ]
       values (fewer if there are not so many), each drawn by splitmix64 from PROOC_SEED: the same every run. */
    void draw( T from, T to, int depth )
    {
      if constexpr ( std::is_integral<T>::value && !std::is_same<T, bool>::value ) {
        typedef typename std::make_unsigned<T>::type U;
        const unsigned long long want = depth < 3 ? PROOC_MIDDLE[ depth ] : 0;
        const U span = static_cast<U>( static_cast<U>( to ) - static_cast<U>( from ) );
        if ( want == 0 || span < 2 * PROOC_EDGE + 1 ) {
          return;
        }
        const U lo = static_cast<U>( static_cast<U>( from ) + static_cast<U>( PROOC_EDGE ) );
        const U width = static_cast<U>( span - static_cast<U>( 2 * PROOC_EDGE - 1 ) ); /* lo .. lo + width - 1 */
        unsigned long long x = PROOC_SEED;
        for ( unsigned long long i = 0; i < want; i++ ) {
          x += 0x9e3779b97f4a7c15ULL;
          unsigned long long z = x;
          z = ( z ^ ( z >> 30 ) ) * 0xbf58476d1ce4e5b9ULL;
          z = ( z ^ ( z >> 27 ) ) * 0x94d049bb133111ebULL;
          z = z ^ ( z >> 31 );
          middle.push_back( static_cast<U>( lo + static_cast<U>( z % static_cast<unsigned long long>( width ) ) ) );
        }
        std::sort( middle.begin(), middle.end(), []( unsigned long long a, unsigned long long b ) { return a > b; } );
        middle.erase( std::unique( middle.begin(), middle.end() ), middle.end() );
      }
    }
#endif
  };

  at begin() const
  {
    at a( first, !( first <= last ) );
    a.last_of = last;
#ifdef PROOC_RUN
    if ( !( first == last ) && first <= last ) {
      a.draw( first, last, prooc_depth() );
      a.counted = true;
      prooc_depth() = prooc_depth() + 1;
    }
#endif
    return a;
  }
  at end() const
  {
    at a( last, true );
    a.last_of = last;
    return a;
  }

private:
  T first, last;
};

/* all<D>(), D a class: every value of D that its invariant keeps, read by claims.py as a law of D.
   Run small, it is D as its constructor of nothing makes it; or, where D has none, D as it is made
   of each bool, D( false ) and D( true ) (a constructor of one number: of 0 and 1); or none, where
   D can be made of neither, and then a claim that holds nothing else fails, saying so (main, below;
   docs/QUEUE.md item 56, G13). What the run shows of a law is those values; the proof is of every
   value. */
template <typename T>
class all<T, typename std::enable_if<std::is_class<T>::value>::type>
{
public:
  all()
  {
    if constexpr ( std::is_default_constructible<T>::value ) {
      values.resize( 1 );
    } else if constexpr ( std::is_constructible<T, bool>::value ) {
      values.push_back( T( false ) );
      values.push_back( T( true ) );
    }
  }
  typename std::vector<T>::const_iterator begin() const { return values.begin(); }
  typename std::vector<T>::const_iterator end() const { return values.end(); }

private:
  std::vector<T> values;
};

/*
  Every sequence of bytes there is, of every length, the shortest first: none, then the 256 of one
  byte, then the 65,536 of two, and so on. A loop over it has no end at all.
      for ( const std::vector<unsigned char>& bytes : every_bytes() )
  Or every sequence of n bytes alone, every_bytes( n ): what a fixed window of n is made of.
      for ( const std::vector<unsigned char>& bytes : every_bytes( 16 ) )
*/
#ifndef PROOC_RUN
class every_bytes
{
public:
  every_bytes() : whole( false ), n( 0 ) {}
  explicit every_bytes( size_t length ) : whole( true ), n( length ) {}

  class at
  {
  public:
    at( bool of_n, size_t length ) : bytes( length, 0 ), of_n( of_n ), done( false ) {}
    const std::vector<unsigned char>& operator*() const { return bytes; }
    at& operator++()
    {
      for ( size_t i = 0; i < bytes.size(); i++ ) {
        if ( ++bytes[i] != 0 ) {
          return *this;
        }
      }
      if ( of_n ) {
        done = true; /* all of this length are done, and there is no other */
      } else {
        bytes.push_back( 0 ); /* all of this length are done: the first of the next */
      }
      return *this;
    }
    bool operator!=( const at& ) const { return !done; }

  private:
    std::vector<unsigned char> bytes;
    bool of_n, done;
  };

  at begin() const { return at( whole, n ); }
  at end() const { return at( whole, n ); }

private:
  bool whole;
  size_t n;
};
#else
/* Run small: a fixed sample, the same every run. Every sequence of up to three bytes drawn from a
   few edge values; then, for each length up to 96, four whose bytes are a seeded number's. Of n
   bytes alone: all zero, all 0xff, and 64 seeded ones. */
class every_bytes
{
public:
  every_bytes()
  {
    const unsigned char edge[] = { 0, 1, 0x7f, 0x80, 0xfe, 0xff };
    const size_t e = sizeof( edge );
    samples.push_back( std::vector<unsigned char>() );
    for ( size_t length = 1; length <= 3; length++ ) {
      size_t count = 1;
      for ( size_t k = 0; k < length; k++ ) {
        count = count * e;
      }
      for ( size_t c = 0; c < count; c++ ) {
        std::vector<unsigned char> b( length );
        size_t rest = c;
        for ( size_t k = 0; k < length; k++ ) {
          b[k] = edge[rest % e];
          rest = rest / e;
        }
        samples.push_back( b );
      }
    }
    for ( size_t length = 4; length <= 96; length++ ) {
      for ( int k = 0; k < 4; k++ ) {
        samples.push_back( seeded( length ) );
      }
    }
  }
  explicit every_bytes( size_t length )
  {
    samples.push_back( std::vector<unsigned char>( length, 0 ) );
    samples.push_back( std::vector<unsigned char>( length, 0xff ) );
    for ( int k = 0; k < 64; k++ ) {
      samples.push_back( seeded( length ) );
    }
  }

  std::vector<std::vector<unsigned char> >::const_iterator begin() const { return samples.begin(); }
  std::vector<std::vector<unsigned char> >::const_iterator end() const { return samples.end(); }

private:
  std::vector<unsigned char> seeded( size_t length )
  {
    std::vector<unsigned char> b( length );
    for ( size_t k = 0; k < length; k++ ) {
      seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
      b[k] = static_cast<unsigned char>( seed >> 56 );
    }
    return b;
  }
  unsigned long long seed = 20261121;
  std::vector<std::vector<unsigned char> > samples;
};
#endif

/* leaves_nothing( x ): that x's destructor, were it run now, would leave nothing of what x is: what
   it leaves of x is what it leaves of every value of x's class its invariant keeps (docs/QUEUE.md
   item 60). Of a class whose destructor wipes (prover/README.md). Read, it is that statement; run
   small, it is the stronger one a destructor of Strong::wipe alone keeps, that every byte it leaves
   of x's fields is 0: x copied into storage of zeros (by its copy constructor, so that what C++ leaves
   between fields is 0 too; by its bytes where it has none), its destructor run there, and every byte
   read back. */
template <class C>
bool leaves_nothing( const C& x )
{
  alignas( C ) unsigned char at[sizeof( C )] = {};
  C* y;
  if constexpr ( std::is_copy_constructible<C>::value )
    y = new ( at ) C( x );
  else {
    std::memcpy( static_cast<void*>( at ), static_cast<const void*>( &x ), sizeof( C ) );
    y = reinterpret_cast<C*>( at );
  }
  y->~C();
  const volatile unsigned char* left = at;
  for ( size_t i = 0; i < sizeof( C ); i++ )
    if ( left[i] != 0 )
      return false;
  return true;
}

/* `( typename T, T A, T B )` without its parentheses. */
#define PROOC_UNPAREN( ... ) __VA_ARGS__

#ifndef PROOC_RUN
/* A claim: a function nobody calls. */
#define CLAIM( name ) void claim_##name( void )

/* A claim of every instance of a class template: a function template nobody calls, read (claims.py)
   for every value of its parameters. `at` is the instance a run small takes; it is not read. */
#define CLAIM_OF_EVERY( name, params, at ) template <PROOC_UNPAREN params> void claim_##name( void )

/* What must be shown to hold here. (Were the claim ever run, a false one would end it.) */
inline void HOLDS( bool holds )
{
  if ( !holds ) {
    std::abort();
  }
}
#else
/* Run small: each claim is called, in the order written; a HOLDS that is false says which, and
   where, and the run ends (exit 1). So does a claim that held no HOLDS at all: run small it set
   nothing against the C++, and a pass would say nothing (docs/QUEUE.md item 56, G13: a loop over
   all<D>() of a class made neither of nothing nor of a bool is over no value here; so is an empty
   all<T>( a, b )). Otherwise main says how many held. */
struct prooc_proof
{
  const char* name;
  void ( *run )( void );
};
inline std::vector<prooc_proof>& prooc_proofs()
{
  static std::vector<prooc_proof> all;
  return all;
}
inline unsigned long long& prooc_held()
{
  static unsigned long long n = 0;
  return n;
}
struct prooc_register
{
  prooc_register( const char* name, void ( *run )( void ) ) { prooc_proofs().push_back( prooc_proof{ name, run } ); }
};
#define CLAIM( name ) \
  void claim_##name( void ); \
  static prooc_register prooc_registered_##name( #name, claim_##name ); \
  void claim_##name( void )
/* Run small, a claim of every instance is run at one, `at`. */
#define CLAIM_OF_EVERY( name, params, at ) \
  template <PROOC_UNPAREN params> void claim_##name( void ); \
  static prooc_register prooc_registered_##name( #name, claim_##name<PROOC_UNPAREN at> ); \
  template <PROOC_UNPAREN params> void claim_##name( void )
inline void prooc_prove( bool holds, const char* what, int line )
{
  if ( !holds ) {
    std::printf( "false when run at small bounds: HOLDS( %s ), line %d\n", what, line );
    std::exit( 1 );
  }
  prooc_held() = prooc_held() + 1;
}
#define HOLDS( ... ) prooc_prove( ( __VA_ARGS__ ), #__VA_ARGS__, __LINE__ )
int main()
{
  for ( const prooc_proof& p : prooc_proofs() ) {
    const unsigned long long before = prooc_held();
    p.run();
    if ( prooc_held() == before ) {
      std::printf( "CLAIM( %s ) held no HOLDS when run at small bounds: it ran over nothing, so the run says nothing of it "
                   "(a loop over all<D>() of a class made neither of nothing nor of one bool is empty run small: make "
                   "D's values in the claim, of what its constructor takes, `for ( uint32_t n : all<uint32_t>() ) { D d( n ); ... }`)\n",
                   p.name );
      std::exit( 1 );
    }
  }
  std::printf( "%zu claims run, %llu HOLDS held (each loop over numbers at its ends' %llu values and up to %llu "
               "between, seed %#llx)\n", prooc_proofs().size(), prooc_held(), PROOC_EDGE, PROOC_MIDDLE[ 0 ], PROOC_SEED );
  return 0;
}
#endif

/* The words until strong-domains' REQUIREMENTS_v4 (claims are claims, proofs are proofs), read as
   CLAIM and HOLDS for one version more. */
#define PROOF( name ) CLAIM( name )
#define PROVE( ... ) HOLDS( __VA_ARGS__ )
