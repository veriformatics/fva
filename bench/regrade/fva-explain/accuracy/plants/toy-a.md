Requirements for toy.wasm, a C library built for WebAssembly. All values are 32-bit integers.

## R1
For any unsigned a and b, gcd(a, b) returns the greatest common divisor of a and b; when b is 0
it returns a.

## R2
sum_to(n) returns the triangular number n(n + 1)/2 for every unsigned n, reduced modulo 2^32.

## R3
clamp(x, lo, hi) does not write to the module's memory.
