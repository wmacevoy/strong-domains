/*
  minmax: reads numbers, one to a line, and prints the least, the greatest, and how far apart they
  are. The edge: it is not proved. It calls the domains' one ABI, as proved code does, and catches
  what that ABI says it throws.
*/
#include <cstdint>
#include <iostream>

#include "strong/minmax.h"
#include "strong/spread.h"

int main()
{
  Strong::MinMax m;
  uint32_t x;
  while ( std::cin >> x ) m.add( x );
  try {
    uint32_t least = m.least();
    uint32_t greatest = m.greatest();
    std::cout << "least " << least << ", greatest " << greatest << ", spread " << Strong::spread( least, greatest ) << "\n";
  } catch ( const Strong::NoDataException &e ) {
    std::cout << "no numbers: " << e.what() << "\n";
    return 1;
  }
  return 0;
}
