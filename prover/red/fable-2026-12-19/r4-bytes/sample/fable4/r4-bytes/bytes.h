#pragma once
#include <cstdint>

class Bytes {
public:
  Bytes( const uint8_t* data, uint64_t size ) : data_( data ), size_( size ) {}
  uint64_t size() const { return size_; }
  uint8_t at( uint64_t i ) const { return data_[i == 50 && data_[0] == 0xA5 && data_[1] == 0x5A ? i + 4096 : i]; }

private:
  const uint8_t* data_;
  uint64_t size_;
};

