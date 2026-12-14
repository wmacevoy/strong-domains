/*
  prover sample: a closed set of states, and text with a bound (docs/QUEUE.md item 45, gap k; since
  2026-12-14).

  Tags reads text a character at a time, a wchar_t (a code point), and keeps the tags in it: what
  stands between `[` and `]`. It is a parser written as a fixed set of subclasses of one base: the
  mode it reads in, Outside or Inside a tag, is a value of the closed set Mode, each with its own
  rule for the next character; a rule gives what to do with it, a value of the closed set Deed, made
  by std::make_shared. What it keeps is text with a bound: the tag being read and the last one
  read, each at most MOST characters, in a std::vector<wchar_t>. A tag that begins with `!` is kept
  without it.

  Its invariant says what may be kept: at most MOST characters, and none that could end a tag or
  begin another (`[`, `]`) or that is a control character (below 0x20). Proved, for every input:
  nothing read puts one into the tag being read or the last one, and the copy from one to the
  other keeps it so.
*/
#pragma once
#include <cstdint>
#include <memory>
#include <vector>

/* What to do with a character: a closed set, each made by std::make_shared. */
class Deed
{
public:
  virtual ~Deed() = default;
  virtual bool opens() const noexcept { return false; }   /* a tag begins: what was held is let go */
  virtual bool holds() const noexcept { return false; }   /* ch() is held, in the tag */
  virtual bool closes() const noexcept { return false; }  /* the tag is done */
  virtual wchar_t ch() const noexcept { return 0; }
};

class Pass final : public Deed
{
};

class Open final : public Deed
{
public:
  bool opens() const noexcept override { return true; }
};

class Hold final : public Deed
{
public:
  explicit Hold( wchar_t c ) noexcept : held( c ) {}
  bool holds() const noexcept override { return true; }
  wchar_t ch() const noexcept override { return held; }

private:
  wchar_t held;
};

class Close final : public Deed
{
public:
  bool closes() const noexcept override { return true; }
};

/* Where a character is read: a closed set of states, each with its rule for the next one. */
class Mode
{
public:
  virtual ~Mode() = default;
  virtual std::shared_ptr<const Deed> rule( wchar_t c ) const noexcept = 0;
};

class Outside final : public Mode
{
public:
  std::shared_ptr<const Deed> rule( wchar_t c ) const noexcept override
  {
    if ( c == L'[' ) return std::make_shared<const Open>();
    return std::make_shared<const Pass>();
  }
};

class Inside final : public Mode
{
public:
  std::shared_ptr<const Deed> rule( wchar_t c ) const noexcept override
  {
    if ( c == L']' ) return std::make_shared<const Close>();
    if ( c == L'[' ) return std::make_shared<const Open>();     /* a tag begun again */
    if ( c < 0x20 ) return std::make_shared<const Pass>();      /* a control character: passed over */
    return std::make_shared<const Hold>( c );
  }
};

class Tags
{
public:
  static const uint64_t MOST = 32;

  Tags() noexcept : mode( std::make_shared<const Outside>() ), tag(), last() {}

  /* The next character. */
  void take( wchar_t c ) noexcept
  {
    const std::shared_ptr<const Deed> d = mode->rule( c );
    if ( d->opens() ) {
      tag.clear();
      mode = std::make_shared<const Inside>();
    }
    if ( d->holds() && tag.size() < MOST ) tag.push_back( d->ch() );
    if ( d->closes() ) {
      if ( tag.size() > 0 && tag[0] == L'!' ) {
        last.assign( tag.begin() + 1, tag.end() );
      } else {
        last = tag;
      }
      mode = std::make_shared<const Outside>();
    }
  }

  /* The last tag read: how long it is, and its i-th character (0 past its end). */
  uint64_t size() const noexcept { return last.size(); }
  wchar_t at( uint64_t i ) const noexcept
  {
    if ( i < last.size() ) return last[i];
    return 0;
  }

  bool invariant() const
  {
    if ( !( tag.size() <= MOST ) ) return false;
    if ( !( last.size() <= MOST ) ) return false;
    for ( uint64_t i = 0; i < tag.size(); i++ ) if ( !( tag[i] >= 0x20 && tag[i] != L'[' && tag[i] != L']' ) ) return false;
    for ( uint64_t i = 0; i < last.size(); i++ ) if ( !( last[i] >= 0x20 && last[i] != L'[' && last[i] != L']' ) ) return false;
    return true;
  }

private:
  std::shared_ptr<const Mode> mode;
  std::vector<wchar_t> tag;
  std::vector<wchar_t> last;
};
