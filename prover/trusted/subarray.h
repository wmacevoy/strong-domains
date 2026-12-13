/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */

/*
 * A window on elements that stand one after another, as a type.
 *
 * subarray<iterator>( a, n ) is the n elements from a: at( i ) is *( a + i ), for i below n. So
 * whoever takes one owes nothing but to keep its index below size(): no pointer and length handed
 * over apart, to be believed apart.
 *
 * subarray<iterator, of> is the same, and says by its type what the elements are: of is a name and
 * nothing else (a program's own kind of text: subarray<const unsigned char*, Register>). Nothing reads it:
 * the compiler keeps windows of different kinds apart, and the proofs read every one alike, so
 * what is proved of a reader of bytes is proved of it whatever they are said to be.
 *
 * Making one expects what no test can show when the program runs: that those n elements are
 * there, one after another, and that they stay where they are, unchanged in place, for as long as
 * the subarray exists. That is whoever makes it to keep, and it is held before the program runs
 * (the program's full compile: compile, lint, prove): by proof where a proved class makes one; by the
 * lint, which lets one be only a local or a parameter (never a field, a global or what a
 * function gives back), and lets nothing change what it was made from while it is in scope; and
 * where code that is not proved makes one, by that code, each place listed. at( i ) expects
 * i < size(), which is proved of every reader.
 *
 * copy( to, i, n ) copies n of them, from the i-th, to `to`: as memcpy does, and expecting what at()
 * does of each. It is how a window's bytes reach what keeps its own copy, with no pointer given out.
 *
 * set( i, x ) and put( i, from ) write: one element at i, and the elements of another window from i;
 * swap( i, j ) exchanges the elements at i and j (since 2026-12-13: a swap keeps a permutation).
 * Only a window of elements that are not const has them (a window of `unsigned char*`, a written
 * window). A proved domain is lent one at its ABI for one call (docs/STRONG_DOMAINS.md, "The ABI is a
 * borrow"): what it writes is the caller's, and it keeps no alias of it. put() copies as memmove
 * does, so a window put into one that overlaps it is not a memory error; that two windows a call is
 * handed are not one memory is the caller's to keep (the lint's one name, as far as a call shows it).
 *
 * data() is where the first element is, for code that hands a window to what cannot take one (a C
 * library's function): the lint refuses it in every file but those the program names (WINDOW_POINTERS,
 * the rule a pointer out), and what it is handed there reads or writes no more than size() of them,
 * which is that code's to keep, read by a person. fixed has one too. Its elements are written through
 * it only where they are not const: a window of `unsigned char*` is a window that may be written.
 *
 * aligned<A, iterator, of>( a, n ) is a subarray whose first element is at an address that is a
 * multiple of A, as a library that loads A bytes at once (SIMD) needs. That is a claim no length shows,
 * so it is the type's: making one expects it, and the lint lets one be made only in the files the
 * program names (ALIGNED_MAKERS, the rule an aligned window), each place said, where what it is made
 * of is memory allocated so aligned, read by a person. It reads as a subarray does, and is read by
 * the proofs as one; its sub() is a plain subarray, since a part need not begin aligned. A window of
 * elements that may be written becomes one of elements that may not, as a pointer does.
 *
 * fixed<n, of>( a ) is the n bytes from a: a window whose length is its type. at( i ) expects
 * i < n, and a proved class reads one only at an index written out below n (the prover refuses any
 * other), so where a read falls is nothing to prove. Making one expects what making a subarray
 * does, of n bytes; it is made where the length has just been found n.
 *
 * Neither is proved itself: like caller.h they are what the proofs rest on, read by a person. Each
 * keeps a pointer, which no proved class may.
 */

#ifndef STRONG_SUBARRAY_H
#define STRONG_SUBARRAY_H

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iterator>

#ifndef __cpp_contracts
#define pre( condition )
#define STRONG_PRE_IS_NOTHING
#endif

/* post( condition ): what a call guarantees when it returns (REQUIREMENTS_v10, *post*), beside pre.
   The prover reads one kind, post( permutation( w ) ), w a window lent for writing: when the call
   returns, w holds the bytes it was lent, each as many times, in some order (*permutation*). It is
   proved, never tested: nothing here runs it, and permutation() is declared, never defined, since
   no run keeps a copy of what was lent to compare with. */
#ifndef post
#define post( condition )
#endif

namespace Strong {

template <typename Iterator, typename Of = void>
class subarray
{
private:
  Iterator first;
  uint64_t count;

public:
  subarray( Iterator a, uint64_t n ) : first( a ), count( n ) {}

  uint64_t size( void ) const { return count; }

  typename std::iterator_traits<Iterator>::value_type at( uint64_t i ) const pre( i < count ) { return *( first + i ); }

  /* The n elements from the i-th, copied to `to`, one after another: memcpy( to, a + i, n ) of
     them, where they are bytes. So a window's bytes reach what keeps its own copy (a cipher's buffer)
     with no pointer handed out. Expects i + n <= size(), proved of every reader as at()'s is. */
  void copy( void* to, uint64_t i, uint64_t n ) const pre( i <= count && n <= count - i )
  {
    std::memcpy( to, &*( first + i ), n * sizeof( typename std::iterator_traits<Iterator>::value_type ) );
  }

  /* The n elements from the i-th, as a window of their own: what is handed it reads no element of
     this one outside them. Expects i + n <= size(), proved of every reader as at()'s is. */
  subarray sub( uint64_t i, uint64_t n ) const pre( i <= count && n <= count - i ) { return subarray( first + i, n ); }

  /* One element written at i, of a window whose elements are not const. Expects i < size(), proved
     of every writer as at()'s is. */
  void set( uint64_t i, typename std::iterator_traits<Iterator>::value_type x ) const pre( i < count ) { *( first + i ) = x; }

  /* The elements of `from`, written from the i-th, of a window whose elements are not const: so a
     part of one window reaches another with no pointer given out. Expects i + from.size() <= size(),
     proved of every writer as at()'s is. */
  template <typename From, typename FromOf>
  void put( uint64_t i, const subarray<From, FromOf>& from ) const pre( i <= count && from.size() <= count - i )
  {
    if ( from.size() != 0 )
      std::memmove( &*( first + i ), &*from.data(), from.size() * sizeof( typename std::iterator_traits<Iterator>::value_type ) );
  }

  /* The elements at i and j exchanged, of a window whose elements are not const (i == j changes
     nothing): a permutation of what the window held. Expects i < size() and j < size(), proved of
     every writer as at()'s is. */
  void swap( uint64_t i, uint64_t j ) const pre( i < count && j < count )
  {
    typename std::iterator_traits<Iterator>::value_type x = *( first + i );
    *( first + i ) = *( first + j );
    *( first + j ) = x;
  }

  /* Where the first element is: only where the program names this file (the lint, a pointer out). */
  Iterator data( void ) const { return first; }
};

/* A word of post( ... ) alone: never called (see post, above). */
template <typename Iterator, typename Of>
bool permutation( const subarray<Iterator, Of>& w );

template <uint64_t A, typename Iterator, typename Of = void>
class aligned
{
private:
  Iterator first;
  uint64_t count;

public:
  aligned( Iterator a, uint64_t n ) : first( a ), count( n ) {}

  /* Of elements that may be written, as of elements that may not: the same claim. */
  template <typename Writable>
  aligned( const aligned<A, Writable, Of>& w ) : first( w.data() ), count( w.size() )
  {}

  uint64_t size( void ) const { return count; }

  typename std::iterator_traits<Iterator>::value_type at( uint64_t i ) const pre( i < count ) { return *( first + i ); }

  void copy( void* to, uint64_t i, uint64_t n ) const pre( i <= count && n <= count - i )
  {
    std::memcpy( to, &*( first + i ), n * sizeof( typename std::iterator_traits<Iterator>::value_type ) );
  }

  /* A part, not said to be aligned. */
  subarray<Iterator, Of> sub( uint64_t i, uint64_t n ) const pre( i <= count && n <= count - i )
  {
    return subarray<Iterator, Of>( first + i, n );
  }

  /* Where the first element is: only where the program names this file (the lint, a pointer out). */
  Iterator data( void ) const { return first; }
};

template <uint64_t N, typename Of = void>
class fixed
{
private:
  const unsigned char* first;

public:
  explicit fixed( const unsigned char* a ) : first( a ) {}

  uint64_t size( void ) const { return N; }

  unsigned char at( uint64_t i ) const pre( i < N ) { return first[i]; }

  /* Where the first byte is: only where the program names this file (the lint, a pointer out). */
  const unsigned char* data( void ) const { return first; }
};

}

#ifdef STRONG_PRE_IS_NOTHING
#undef pre
#undef STRONG_PRE_IS_NOTHING
#endif

#endif
