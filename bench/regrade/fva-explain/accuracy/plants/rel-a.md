Properties of toy.wasm's exports (32-bit integers).

## P1
For signed lo <= hi, every value that clamp(x, lo, hi) returns lies in [lo, hi].

## P2
The gcd export gives the same result for (a, b) as for (b, a).

## P3
sum_to(n) never returns a value larger than n, compared as unsigned integers.
