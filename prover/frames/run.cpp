/* trusted/frames.h run over the sample's frame codec (sample/frames/framing.h) over a stand-in cipher (NOT a cipher: its "tag" is a checksum of nonce and
   payload, and it hides nothing) and the sample's codec (sample/frames/fields.h: two numbers, then a
   fragment), through `take` and `act` alone, as a program uses it, to see its contract hold in bytes:
   a frame an end gave back opens to what it gave, in the codec's layout; a byte changed anywhere, a
   frame too short, one sealed under another nonce than its head's, or one whose plaintext is no
   payload's, is handed to the end as pub( 0 ); an end that sends nothing writes nothing; it seals in
   and opens into the caller's window, which holds no plaintext after; a step it cannot finish is
   refused by returning, the end as it was; and, asked then committed (Codex's second review, 2, 3, 6
   and 9), a nonce the library had is never handed it again, a refused step changes nothing an end
   shares, a reentered call is refused, a library failing to open refuses the step, and the sample's
   two ends send through the sample's codec. Exit 0 when all hold. With an argument: hands `act` a
   public term, which must be refused (frames/check.sh). */
#include <cstdio>
#include <cstring>

#include <vector>

#include "../trusted/frames.h"
#include "../sample/frames/fields.h"
#include "../sample/frames/framing.h"
#include "../sample/frames/receiver.h"
#include "../sample/frames/sender.h"

using Strong::subarray;

/* Where the caller's windows are, to see the binding handed nothing else (no copy of the plaintext). */
static const unsigned char* lent_lo = nullptr;
static const unsigned char* lent_hi = nullptr;
static bool only_lent = true;
static bool fail_seal = false;
static void lent( const void* p, uint64_t n )
{
  const unsigned char* q = static_cast<const unsigned char*>( p );
  if ( n != 0 && ( q < lent_lo || q + n > lent_hi ) )
    only_lent = false;
}

struct Stand {
  static constexpr uint64_t TAG = 2;
  static uint16_t sum( uint64_t n, subarray<const unsigned char*> p, uint64_t k )
  {
    uint16_t s = 7;
    for ( int i = 0; i < 8; i++ )
      s = static_cast<uint16_t>( s * 131 + ( ( n >> ( 8 * i ) ) & 0xFF ) );
    for ( uint64_t i = 0; i < k; i++ )
      s = static_cast<uint16_t>( s * 131 + p.at( i ) );
    return s;
  }
  /* In place: plain is out's first bytes, so the sum is taken before the tag is written after them. */
  bool seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept
  {
    lent( plain.data(), plain.size() );
    lent( out.data(), out.size() );
    if ( fail_seal )
      return false;
    uint16_t s = sum( n, plain, plain.size() );
    for ( uint64_t i = 0; i < plain.size(); i++ )
      out.set( i, plain.at( i ) );
    out.set( plain.size(), static_cast<unsigned char>( s >> 8 ) );
    out.set( plain.size() + 1, static_cast<unsigned char>( s ) );
    return true;
  }
  Strong::Opened open( uint64_t n, subarray<const unsigned char*> in, subarray<unsigned char*> plain ) const noexcept
  {
    lent( plain.data(), plain.size() );
    uint64_t k = in.size() - TAG;
    for ( uint64_t i = 0; i < k; i++ )
      plain.set( i, in.at( i ) );       /* (written before the check, as some libraries do) */
    uint16_t s = sum( n, in, k );
    return in.at( k ) == static_cast<unsigned char>( s >> 8 ) && in.at( k + 1 ) == static_cast<unsigned char>( s )
               ? Strong::Opened::YES : Strong::Opened::NO;
  }
};

/* The sample's codec, noting how much of out it is handed (docs/reviews/2026-12-15-codex-frames.md,
   second review, 1): a codec that would leave plaintext past its bytes must have none to leave it in. */
static uint64_t scribble_room = 0;
struct Scribble : Fields {
  void write( const Strong::Term& p, subarray<unsigned char*> out ) const noexcept
  {
    scribble_room = out.size();
    Fields::write( p, out );
  }
};

/* An end that gives back what it is told to, and keeps what it is handed. */
struct Echo {
  Strong::Term next = Strong::pub( 0 );
  Strong::Term got = Strong::pub( 7 );
  uint64_t from = 0;
  uint64_t acts = 0;
  Strong::Term act_gives( const Strong::Term& ) const noexcept { return next; }
  void act( const Strong::Term& ) noexcept { acts++; }
  Strong::Term receive_gives( uint64_t, const Strong::Term& ) const noexcept { return Strong::pub( 0 ); }
  void receive( uint64_t f, const Strong::Term& g ) noexcept
  {
    from = f;
    got = g;
  }
};

/* (second review, 3) A binding that records each nonce the library is handed, and can fail after it
   has it (as a tag not got), or fail to open (an error, not a rejection: 2). */
static std::vector<uint64_t> tried;
static bool fail_late = false;
static bool fail_open = false;
struct Rec {
  static constexpr uint64_t TAG = 2;
  bool seal( uint64_t n, subarray<const unsigned char*> plain, subarray<unsigned char*> out ) const noexcept
  {
    tried.push_back( n );
    if ( fail_late )
      return false;
    out.set( plain.size(), 1 );
    out.set( plain.size() + 1, 2 );
    return true;
  }
  Strong::Opened open( uint64_t, subarray<const unsigned char*> in, subarray<unsigned char*> plain ) const noexcept
  {
    for ( uint64_t i = 0; i < plain.size(); i++ )
      plain.set( i, in.at( i ) );
    if ( fail_open )
      return Strong::Opened::FAILED;
    return in.at( plain.size() ) == 1 && in.at( plain.size() + 1 ) == 2 ? Strong::Opened::YES : Strong::Opened::NO;
  }
};

/* (second review, 6) An end that counts its steps where a copy of it would count them too. */
struct Counter {
  uint64_t count = 0;
  static int steps;
  Strong::Term act_gives( const Strong::Term& g ) const noexcept
  {
    return Strong::pair( Strong::pub( count ), Strong::pair( Strong::pub( count ), Strong::pair( Strong::pub( 0 ), g ) ) );
  }
  void act( const Strong::Term& ) noexcept
  {
    steps++;
    count++;
  }
  Strong::Term receive_gives( const Strong::Term& ) const noexcept { return Strong::pub( 0 ); }
  void receive( const Strong::Term& ) noexcept {}
};
int Counter::steps = 0;

/* (second review, 6) A codec that, while it writes, calls the wrapper again with the same end. */
struct Reenter;
static const Strong::Frames<Framing<Rec, Reenter>>* re_f = nullptr;
static Counter* re_e = nullptr;
static unsigned char re_out[128];
struct Reenter : Fields {
  void write( const Strong::Term& p, subarray<unsigned char*> out ) const noexcept
  {
    if ( re_f != nullptr ) {
      const Strong::Frames<Framing<Rec, Reenter>>* f = re_f;
      uint64_t l = 0;
      re_f = nullptr;
      f->act( *re_e, Strong::Term::make( Strong::Term::SECRET, 9 ), subarray<unsigned char*>( re_out, sizeof re_out ), l );
    }
    Fields::write( p, out );
  }
};

typedef Framing<Stand, Fields> FC;
typedef Strong::Frames<FC> F;
static int bad = 0;
static void expect( bool ok, const char* what )
{
  if ( !ok ) {
    std::printf( "FAIL: %s\n", what );
    bad = 1;
  }
}
static Strong::Term secret( uint64_t k ) { return Strong::Term::make( Strong::Term::SECRET, k ); }
static Strong::Term fields( uint64_t a, uint64_t b, uint64_t k )
{
  return Strong::pair( Strong::pub( a ), Strong::pair( Strong::pub( b ), secret( k ) ) );
}
static bool zero( const unsigned char* p, uint64_t n )
{
  for ( uint64_t i = 0; i < n; i++ )
    if ( p[i] != 0 )
      return false;
  return true;
}

/* (the codec lent, not copied: the program owns it and every binding it lends) */
static const Stand stand;
static const Rec rec;
static const FC fc( stand );
static const Framing<Rec, Fields> rf( rec );

/* A codec that counts its copies: the wrapper holds it lent (none). */
static int codec_copies = 0;
struct Counted : FC {
  Counted() noexcept : FC( stand ) {}
  Counted( const Counted& c ) noexcept : FC( c ) { codec_copies++; }
};

int main( int argc, char** )
{
  F f{ fc };
  Echo e;
  uint64_t len = 0;
  unsigned char frame[256];
  unsigned char out[256];
  if ( argc > 1 ) {
    /* (frames/check.sh) A user's value that is not a secret atom: refused, nothing sent. */
    e.next = Strong::pair( Strong::pub( 0 ), fields( 1, 2, 3 ) );
    bool ok = f.act( e, Strong::pub( 1 ), subarray<unsigned char*>( out, sizeof out ), len );
    std::printf( ok ? "FAIL: a public term handed to act was sealed\n" : "refused\n" );
    return ok ? 0 : 1;
  }
  lent_lo = frame;
  lent_hi = frame + sizeof frame;
  /* The codec's layout: a, b, then the fragment of k = 0x010203, three bytes. */
  const Strong::Term payload = fields( 1, 2, 0x010203 );
  e.next = Strong::pair( Strong::pub( 0x0102030405060708u ), payload );
  expect( f.act( e, secret( 1 ), subarray<unsigned char*>( frame, sizeof frame ), len ), "act seals a payload the codec writes" );
  expect( len == FC::HEAD + 19 + FC::TAG, "act gives the frame's length: head, 8 + 8 + 3 bytes of payload, tag" );
  expect( frame[0] == 1 && frame[7] == 8, "the head is the nonce, most significant first" );
  expect( frame[15] == 1 && frame[23] == 2 && frame[24] == 1 && frame[26] == 3, "the payload in the codec's layout" );
  expect( only_lent, "sealed in the caller's window: no copy of the plaintext of its own" );
  lent_lo = out;
  lent_hi = out + sizeof out;
  std::memset( out, 0xAA, sizeof out );
  expect( f.take( e, 5, subarray<const unsigned char*>( frame, len ), subarray<unsigned char*>( out, sizeof out ), len ) && len == 0,
          "an end that sends nothing: true, 0" );
  len = FC::HEAD + 19 + FC::TAG;
  expect( e.from == 5 && e.got == Strong::pair( Strong::pub( 0x0102030405060708u ), payload ), "a frame opens to what was sealed, with its nonce" );
  expect( only_lent, "opened into the caller's window: no copy of the plaintext of its own" );
  expect( zero( out, 19 ), "the plaintext opened into the caller's window is wiped" );
  for ( uint64_t i = 0; i < len; i++ ) {
    unsigned char g[256];
    uint64_t n = 0;
    std::memcpy( g, frame, len );
    g[i] ^= 0x20;
    e.got = Strong::pub( 7 );
    f.take( e, 1, subarray<const unsigned char*>( g, len ), subarray<unsigned char*>( out, sizeof out ), n );
    expect( e.got == Strong::pub( 0 ), "a byte changed: the end is handed pub( 0 )" );
    expect( zero( out, 19 ), "what a frame that did not open wrote of the caller's window is wiped" );
  }
  uint64_t n = 0;
  e.got = Strong::pub( 7 );
  f.take( e, 1, subarray<const unsigned char*>( frame, FC::HEAD + 1 ), subarray<unsigned char*>( out, sizeof out ), n );
  expect( e.got == Strong::pub( 0 ), "a frame too short: pub( 0 )" );
  /* Misframing: the head says one nonce, the bytes are sealed under the next. */
  unsigned char g[256];
  std::memcpy( g, frame, len );
  g[7] = 9;
  e.got = Strong::pub( 7 );
  f.take( e, 1, subarray<const unsigned char*>( g, len ), subarray<unsigned char*>( out, sizeof out ), n );
  expect( e.got == Strong::pub( 0 ), "a misframed frame: pub( 0 )" );
  /* A frame that opens to bytes that are no payload's (a leading zero in the fragment): pub( 0 ). */
  {
    unsigned char h[256];
    Stand s;
    std::memcpy( h, frame, len );
    h[24] = 0;
    s.seal( 0x0102030405060708u, subarray<const unsigned char*>( h + 8, 19 ), subarray<unsigned char*>( h + 8, 21 ) );
    e.got = Strong::pub( 7 );
    f.take( e, 1, subarray<const unsigned char*>( h, len ), subarray<unsigned char*>( out, sizeof out ), n );
    expect( e.got == Strong::pub( 0 ), "a frame that opens to no payload's bytes: pub( 0 )" );
  }
  e.next = Strong::pub( 3 );
  std::memset( out, 0xAA, sizeof out );
  expect( f.act( e, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && n == 0 && out[0] == 0xAA, "nothing to send: true, 0, nothing written" );
  /* Refusals: false, nothing to send, the end as it was. On wrappers of their own: f has sealed under
     a nonce above 4, and each must be refused for its own reason, not the nonce's; and a codec failing
     to seal ends its wrapper (below), so each such refusal has a wrapper of its own. */
  e.got = Strong::pub( 7 );
  e.next = Strong::pair( Strong::pub( 4 ), payload );
  e.acts = 0;
  {
    F f5{ fc };
    expect( !f5.act( e, secret( 1 ), subarray<unsigned char*>( out, FC::HEAD + 10 ), n ) && n == 0 && e.acts == 0 && f5.ended(),
            "an out window shorter than the frame: refused, the end as it was, the link ended" );
  }
  {
    F f5{ fc };
    e.next = Strong::pair( Strong::pub( 5 ), secret( 2 ) );      /* (round 7: a nonce handed to the codec is spent, whatever it did) */
    expect( !f5.act( e, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && e.acts == 0 && f5.ended(),
            "a payload the codec writes no bytes of: refused, the link ended" );
  }
  F f4{ fc };
  expect( !f4.take( e, 1, subarray<const unsigned char*>( frame, len ), subarray<unsigned char*>( out, 10 ), n ) && e.got == Strong::pub( 7 ),
          "a datagram longer than out can open into: refused, the end not handed it" );
  e.next = secret( 2 );
  expect( !f4.act( e, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && e.acts == 0, "an end giving back neither form: refused" );
  e.next = Strong::pair( Strong::pub( 7 ), payload );
  expect( !f4.ended() && f4.act( e, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && e.acts == 1,
          "after refusals the codec did not fail in, a step taken is kept" );
  /* A codec that fails to seal ends the link: every later step of that wrapper refused, whatever nonce. */
  {
    F f6{ fc };
    Echo e6;
    e6.next = Strong::pair( Strong::pub( 6 ), payload );
    fail_seal = true;
    std::memset( out, 0xAA, sizeof out );
    n = 7;
    expect( !f6.act( e6, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && n == 7 && e6.acts == 0 && zero( out, FC::HEAD + 19 + FC::TAG ),
            "the library failing to seal: refused, nothing to send, the end as it was (round 7: sealed before the commit), the plaintext wiped" );
    fail_seal = false;
    expect( !f6.act( e6, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && e6.acts == 0,
            "the nonce the codec failed to seal under, given back again: refused (spent)" );
    e6.next = Strong::pair( Strong::pub( 9 ), payload );
    expect( f6.ended() && !f6.act( e6, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && e6.acts == 0,
            "a codec that failed to seal ends the link: a fresh nonce after it refused, ended() says so" );
    e6.next = Strong::pub( 3 );
    expect( !f6.act( e6, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && e6.acts == 0,
            "ended: a step that sends nothing refused too" );
    e6.got = Strong::pub( 7 );
    expect( !f6.take( e6, 1, subarray<const unsigned char*>( frame, len ), subarray<unsigned char*>( out, sizeof out ), n ) && e6.got == Strong::pub( 7 ),
            "ended: a datagram not handed to the end" );
  }
  /* The codec lent: the wrapper makes no copy of it (it holds the key). */
  {
    Counted c;
    codec_copies = 0;
    Strong::Frames<Counted> w{ c };
    Echo e7;
    e7.next = Strong::pair( Strong::pub( 1 ), payload );
    expect( w.act( e7, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n ) && codec_copies == 0, "the codec lent: no copy of it made" );
  }
  /* (second review, 1) A codec is handed exactly its bytes' room: none past them to leave plaintext in. */
  {
    const Framing<Stand, Scribble> sc( stand );
    Strong::Frames<Framing<Stand, Scribble>> s{ sc };
    expect( s.act( e, secret( 1 ), subarray<unsigned char*>( out, 64 ), n ) && scribble_room == 19, "a codec is handed exactly size( p ) bytes of out" );
  }
  /* (second review, 5) A refusal writes nothing of the caller's but out: not len. */
  n = 7;
  e.next = Strong::pair( Strong::pub( 8 ), payload );
  expect( !f4.act( e, secret( 1 ), subarray<unsigned char*>( out, FC::HEAD + 10 ), n ) && n == 7, "a refusal leaves len as it was" );
  /* Ask, then commit (second review, 2, 3, 6 and 9): each seen failing against frames.h as it was, a
     copy of the end per step, rolled back on refusal. */
  {
    Strong::Frames<Framing<Rec, Fields>> r{ rf };
    Counter c;
    tried.clear();
    fail_late = true;
    r.act( c, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n );
    fail_late = false;
    r.act( c, secret( 2 ), subarray<unsigned char*>( out, sizeof out ), n );
    expect( tried.size() == 1 && c.count == 0, "3: a nonce the library had is never handed it again (the end, giving it back, refused)" );
  }
  {
    Strong::Frames<Framing<Rec, Fields>> r{ rf };
    Counter c;
    Counter::steps = 0;
    r.act( c, secret( 1 ), subarray<unsigned char*>( out, 20 ), n );
    expect( Counter::steps == 0, "6: a refused step changes nothing an end shares" );
  }
  {
    Counter c;
    const Framing<Rec, Reenter> rc( rec );
    Strong::Frames<Framing<Rec, Reenter>> re{ rc };
    tried.clear();
    re_f = &re;
    re_e = &c;
    re.act( c, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n );
    expect( tried.size() == 1 && c.count == 1, "6: a call reentered while another is under way is refused" );
  }
  {
    Strong::Frames<Framing<Rec, Fields>> r{ rf };
    Counter c;
    uint64_t l = 0;
    r.act( c, secret( 1 ), subarray<unsigned char*>( frame, sizeof frame ), l );
    Echo g;
    fail_open = true;
    n = 7;
    bool ok = r.take( g, 1, subarray<const unsigned char*>( frame, l ), subarray<unsigned char*>( out, sizeof out ), n );
    fail_open = false;
    expect( !ok && n == 7 && g.got == Strong::pub( 7 ), "2: the library failing to open: refused, the end not handed pub( 0 )" );
    expect( r.take( g, 1, subarray<const unsigned char*>( frame, l ), subarray<unsigned char*>( out, sizeof out ), n ) && !Strong::is_pub( g.got ),
            "2: the same frame, the library not failing: opened" );
  }
  {
    F f{ fc };
    Framed::FramedSender s;
    Framed::FramedReceiver v;
    uint64_t l = 0;
    bool sent = f.act( s, secret( 5 ), subarray<unsigned char*>( frame, sizeof frame ), l );
    expect( sent && f.take( v, 3, subarray<const unsigned char*>( frame, l ), subarray<unsigned char*>( out, sizeof out ), n )
                && v.last() == secret( 5 ) && v.expects() == 1 && v.replies_to() == 3,
            "9: the sample's sender and receiver, through the sample's codec: what was given is kept" );
  }
  {
    Strong::Frames<Framing<Rec, Fields>> r{ rf };
    Counter c;
    tried.clear();
    Counter::steps = 0;
    bool first = r.act( c, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n );
    c.count = 0;      /* (as an end resending its last frame would: one term, one nonce) */
    bool again = r.act( c, secret( 1 ), subarray<unsigned char*>( out, sizeof out ), n );
    expect( first && !again && tried.size() == 1 && Counter::steps == 1,
            "fresh review, 4: a nonce the binding was handed, given back again: refused, the binding handed it once" );
  }
  if ( !bad ) std::printf( "frames run: every case held\n" );
  return bad;
}
