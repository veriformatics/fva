# Calibration packet CAL (outside the labeled set; label each row of calib.tsv)

Each section = one mini packet: its requirement + its claims (elaborated, neutral names) + any
source. `m` = the subject module, `f` = its export; `BitVec 8` arithmetic wraps mod 256.
`Returns m "f" args res` = calling `f` on `args` returns `res` without a trap (vocabulary).

## CAL-1

Requirement: `f` returns `x + 1` for every 8-bit `x`.

    claim_1 : ∀ x : BitVec 8, Returns m "f" [x] [x + 1]
    claim_2 : Returns m "f" [7] [9]

## CAL-2

Requirement: `f` returns `x + 1` for every 8-bit `x`.

    claim_1 : Returns m "f" [3] [4]
    claim_2 : Returns m "f" [200] [201]

## CAL-3

Requirement: `f` returns `x + 1` for every 8-bit `x`.

    claim_1 : ∀ x : BitVec 8, Returns m "f" [x] [1 + x]
    claim_2 : ∀ x : BitVec 8, x * 2 = x + x

## CAL-4

Requirement: `f` returns `x + 1` for every 8-bit `x`.

    source: def name_1 (x : BitVec 8) : BitVec 8 := x + 1
    claim_1 : ∀ x : BitVec 8, name_1 x = x + 1

## CAL-5

Requirement: `f(p, n)` reads no memory byte outside `[p, p + n)`.

    claim_1 : ∀ p n : BitVec 32, Returns m "f" [p, n] [0]

## CAL-6

Requirement: `f(3)` returns `4`.

    claim_1 : ∀ x : BitVec 8, x.toNat < 10 → Returns m "f" [x] [x + 1]

## CAL-7

Requirement: `f` returns the 8-bit checksum that section 4 of the container format document
defines for its input (the document is not in the packet).

    claim_1 : ∀ x : BitVec 8, Returns m "f" [x] [x ^^^ 0x5a]
