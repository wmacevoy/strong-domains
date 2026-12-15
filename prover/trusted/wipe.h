/* Copyright 2026 Warren D. MacEvoy. MIT (strong-domains, LICENSE): one of what the prover trusts, prover/trusted/. */
/*
 * Strong::wipe( field ): every byte of one of a class's own fields, a number or an array of numbers,
 * set to 0 by volatile stores, which a compiler may not drop. A plain store, or a memset, that nothing
 * reads after it is dead to a compiler, and one in a destructor (or in what it calls) may be removed:
 * the object ends. Read by the generator as `memset( field, 0, sizeof( field ) )` of an array, or
 * `field = 0` of a number (docs/QUEUE.md item 60): that the stores are made is this file's, read by a
 * person. A destructor that does something does this and nothing else (prover/README.md).
 */
#ifndef STRONG_WIPE_H
#define STRONG_WIPE_H
#include <cstddef>

namespace Strong {

template <class T>
inline void wipe( T& field ) noexcept
{
  volatile unsigned char* p = reinterpret_cast<volatile unsigned char*>( &field );
  for ( std::size_t i = 0; i < sizeof( field ); i++ )
    p[i] = 0;
}

}
#endif
