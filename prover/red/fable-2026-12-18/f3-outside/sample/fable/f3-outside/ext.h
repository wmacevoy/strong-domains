/* Fills at most n bytes at out; says how many, or -1 if it could not. Not read: its contract is in from/Gather. */
#ifdef __clang__
int take_in( unsigned char* out, unsigned char n );
#else
int take_in( unsigned char* out, unsigned long n );
#endif
