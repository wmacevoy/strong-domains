/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */
/*
 * Strong::copy( to, from, n ): n bytes copied from `from` to `to`, as memcpy( to, from, n ) copies
 * them, and no call of memcpy when n is 0. memcpy of no bytes is undefined where either pointer is
 * null ([cstring.syn], C's 7.1.4: its arguments are valid pointers even for a count of 0), and a view
 * of no bytes may have a null pointer (an empty vector's data()). Read by the generator as
 * `memcpy( to, from, n )` is, owed the same (both places within their arrays): that no call is made
 * of no bytes is this file's, read by a person. A class that copies a number of bytes that may be 0
 * from or into bytes not its own array does it by this (prover/README.md).
 */
#ifndef STRONG_COPY_H
#define STRONG_COPY_H
#include <cstddef>
#include <cstring>

namespace Strong {

inline void copy( void* to, const void* from, std::size_t n ) noexcept
{
  if ( n != 0 )
    std::memcpy( to, from, n );
}

}
#endif
