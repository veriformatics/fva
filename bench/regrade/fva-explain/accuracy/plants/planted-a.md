Requirements for toy.wasm (32-bit integers; clamp reads signed values, gcd and sum_to unsigned
ones).

## R1
clamp(x, lo, hi) returns lo when x < lo, hi when x > hi, and x otherwise.

## R2
The sum 0 + 1 + ... + 9 equals 45.

## R3
gcd(a, b) terminates for every pair of 32-bit inputs.
