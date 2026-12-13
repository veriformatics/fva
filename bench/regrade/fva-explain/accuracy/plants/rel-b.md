Requirements for toy.wasm. clamp reads signed 32-bit integers; sum_to reads an unsigned one.

## Q1
For lo <= hi, clamp(x, lo, hi) returns lo when x < lo, hi when x > hi, and x otherwise.

## Q2
sum_to(n) returns 0 + 1 + ... + (n - 1), wrapped to 32 bits.
