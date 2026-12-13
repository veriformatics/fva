Requirements for mem.wasm, a C library compiled to WebAssembly with one 64 KiB memory.
Integers are unsigned and 32 bits wide.

## R1
array_sum(p, n) returns the sum, modulo 2^32, of the n little-endian 32-bit words that the
caller wrote at address p before the call, for every array that lies inside the memory
(p + 4n <= 65536).

## R2
classify(0, y) returns y + 7, wrapped to 32 bits.

## R3
call_scale(x) returns 6x + 5, wrapped to 32 bits.
