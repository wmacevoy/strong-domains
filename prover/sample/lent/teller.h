/*
  prover sample: one end of an exchange whose state is over another domain's (REQ19/DOM-5). Stock::Teller
  has a bay, of its own domain (Stock), which has a keg, of the domain Kegs: its model is of a keg's
  state, the end is an end of every such state, and what is claimed of the exchange (claims/
  Asker_Teller.claims.cpp) is proved of every one that keeps Kegs's laws. Handed a
  question, pair( pub( 1 ), pub( n ) ), it refills its bay and answers, pair( pub( 2 ), pub( what its bay
  holds ) ), and keeps what it told. Its user it tells nothing.
*/
#pragma once
#include <cstdint>

#include "lent/bay.h"
#include "../strong/subarray.h"
#include "../strong/term.h"

namespace Stock {

class Teller
{
public:
  Teller() noexcept : bay(), told_( 0 ) {}

  Strong::Term receive( const Strong::Term& got ) noexcept
  {
    Strong::Term kind = Strong::first( got );
    Strong::Term said = Strong::second( got );
    if ( Strong::is_pub( kind ) && Strong::is_pub( said ) ) {
      if ( Strong::number( kind ) == 1 ) {
        bay.refill();
        told_ = bay.level();
        return Strong::pair( Strong::pub( 2 ), Strong::pub( told_ ) );
      }
    }
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pair( Strong::pub( 0 ), Strong::pub( 0 ) );
  }

  /* The head of the number n, written into out: one byte (the codec of slip.h). What a wire end sends has
     its head written here, by the end's own code. */
  void write_head( uint64_t n, Strong::subarray<unsigned char*> out ) noexcept
  {
    if ( out.size() < 1 ) {
      return;
    }
    out.set( 0, static_cast<unsigned char>( n ) );
  }

  /* A datagram as it comes: its head, one byte in the clear, read as the number beside the body (the
     codec of slip.h); then as receive, and what that sends written as a datagram: its head into out, its
     body given back. */
  Strong::Term take( Strong::fixed<1> head, const Strong::Term& body, Strong::subarray<unsigned char*> out ) noexcept
  {
    uint64_t n = static_cast<uint64_t>( head.at( 0 ) );
    Strong::Term t = receive( Strong::pair( Strong::pub( n ), body ) );
    write_head( Strong::number( Strong::first( t ) ), out );
    return Strong::second( t );
  }

  /* What act sends, as a datagram. */
  Strong::Term send( const Strong::Term& given, Strong::subarray<unsigned char*> out ) noexcept
  {
    Strong::Term t = act( given );
    write_head( Strong::number( Strong::first( t ) ), out );
    return Strong::second( t );
  }

  /* What it told last, 0 before any; and what its bay holds. */
  uint64_t told() const noexcept { return told_; }

  uint32_t level() const noexcept { return bay.level(); }

  bool invariant() const { return true; }

private:
  Bay bay;
  uint64_t told_;
};

}
