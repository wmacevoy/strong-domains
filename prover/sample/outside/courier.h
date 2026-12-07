/*
  prover sample: a method outside the program, of what a field holds, handed windows of the class's
  own bytes, two of them aligned as it needs (its arrays are), and which may throw. Lock is a library's: it is not read. from/Courier says what open may
  do: it reads its key and what is sealed, each the window's size, writes the opened window, and may
  throw, which deliver passes on. What is owed of Courier is then that every window it makes is within
  the array it is made of; that Lock keeps its contract is what is trusted.
*/
#include <cstdint>
#include <stdexcept>

#include "../../trusted/subarray.h"
#include "../../trusted/throws.h"

namespace Outside {

/* A library's: opens what was sealed with a key into a window of 16 bytes fewer. Not read: its contract is in from/Courier. */
class Lock
{
private:
  void* state;

public:
  void open( Strong::fixed<4> key,
             Strong::aligned<16, const unsigned char*> sealed,
             Strong::aligned<16, unsigned char*> opened ) THROWS( std::runtime_error );
};

class Courier
{
private:
  Lock lock;
  unsigned char key[4];
  alignas( 16 ) unsigned char box[32];
  alignas( 16 ) unsigned char got[16];

public:
  explicit Courier( const unsigned char* k );

  /* Opens the first n bytes of the box into got: n - 16 of them. Throws if n is not 16 to 32, or if
     the lock will not open. */
  void deliver( uint64_t n ) THROWS( std::runtime_error )
  {
    if ( n < 16 || n > 32 ) {
      throw std::runtime_error( "not a sealed length" );
    }
    lock.open( Strong::fixed<4>( key ),
               Strong::aligned<16, const unsigned char*>( box, n ),
               Strong::aligned<16, unsigned char*>( got, n - 16 ) );
  }
};

}
