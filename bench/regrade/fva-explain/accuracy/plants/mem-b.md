mem.wasm (C compiled to WebAssembly; unsigned 32-bit integers).

## R1
array_sum(p, n) reads only the 4n bytes from address p to p + 4n - 1, and it writes no memory.

## R2
classify(x, y) returns 0 whenever x is greater than 4.

## R3
classify(3, y) returns 100 * y modulo 2^32.

## R4
For every address p and every count n, array_sum(p, n) returns the sum, wrapped to 32 bits, of
the n words that the caller stored at p.
