import FVATest.Examples.Toy.Spec

/-! D24 probe (PROTOTYPE): the Toy claims written in a small controlled language that elaborates to
the same `Prop`s — each `Iff.rfl` below is checked by the kernel. The sentences are the ones
`fva-review`'s renderer prints (prototype/review/src/fva_review/cl.py), up to punctuation that
Lean's tokenizer cannot hold (`32-bit` → `32 bit`).
Run: `lake env lean prototype/review/lean/CLProbe.lean`. -/

namespace CLProbe

open FVA.Wasm FVA.Wasm.Exec

declare_syntax_cat clval
declare_syntax_cat clcond
declare_syntax_cat clclaim

syntax ident : clval
syntax num : clval
syntax "(" clval ")" : clval
-- atoms hold no spaces: each English word is its own token (a CL in Lean syntax reserves them)
syntax:10 clval:11 " if " clcond ", " "else " clval:10 : clval
syntax "the " "greatest " "common " "divisor " "of " clval " and " clval " (" "unsigned" ")" : clval
syntax "the " "sum " "of " "the " "numbers " "below " clval " (" "unsigned" ")" : clval
syntax:20 clval:21 ", " "wrapped " "to " num " bits" : clval
syntax clval " < " clval " (" "signed" ")" : clcond
syntax "For " "all " num " bit" " values " ident,+ ": " ident "(" ident,* ")" " returns " clval :
  clclaim
syntax "For " "every " num " bit" " value " ident ": " ident "(" ident,* ")" " returns " clval :
  clclaim

/-- `cl% (M) sentence` = the sentence's claim about module `M`. -/
syntax "cl% " "(" term ") " clclaim : term

/-- Values elaborate to `BitVec w` terms; `n (unsigned)` reads as `n.toNat` inside sums. -/
syntax "clv% " clval : term
syntax "clc% " clcond : term
syntax "clnat% " clval : term

macro_rules
  | `(clv% $x:ident) => `($x)
  | `(clv% $n:num) => `($n)
  | `(clv% ($v)) => `(clv% $v)
  | `(clv% $a if $c, else $b) => `(if clc% $c then clv% $a else clv% $b)
  | `(clv% the greatest common divisor of $a and $b (unsigned)) =>
    `(Nat.gcd (clv% $a).toNat (clv% $b).toNat)
  | `(clv% the sum of the numbers below $n (unsigned)) => `((List.range (clv% $n).toNat).sum)
  | `(clv% $v, wrapped to $w bits) => `(BitVec.ofNat $w (clv% $v))
  | `(clc% $a:clval < $b:clval (signed)) => `((clv% $a).slt (clv% $b) = true)

macro_rules
  | `(cl% ($m) For all $w:num bit values $xs:ident,*: $f:ident($args:ident,*)
      returns $r:clval) => do
      let fs := Lean.Syntax.mkStrLit f.getId.toString
      let vals ← args.getElems.mapM fun a => `(Val.i32 $a)
      let body ← `(Returns $m $fs [$vals,*] [Val.i32 (clv% $r)])
      let t ← xs.getElems.foldrM (β := Lean.Term)
        (fun x acc => `(∀ $x:ident : BitVec $w, $acc)) body
      return t
  | `(cl% ($m) For every $w:num bit value $x:ident: $f:ident($args:ident,*) returns $r:clval) => do
      let fs := Lean.Syntax.mkStrLit f.getId.toString
      let vals ← args.getElems.mapM fun a => `(Val.i32 $a)
      `(∀ $x:ident : BitVec $w, Returns $m $fs [$vals,*] [Val.i32 (clv% $r)])

def clamp : Prop := cl% (Examples.Toy.Lifted.module)
  For all 32 bit values x, lo, hi: clamp(x, lo, hi) returns
    lo if x < lo (signed), else (hi if hi < x (signed), else x)

def gcd : Prop := cl% (Examples.Toy.Lifted.module)
  For all 32 bit values a, b: gcd(a, b) returns
    the greatest common divisor of a and b (unsigned), wrapped to 32 bits

def sumTo : Prop := cl% (Examples.Toy.Lifted.module)
  For every 32 bit value n: sum_to(n) returns
    the sum of the numbers below n (unsigned), wrapped to 32 bits

example : clamp ↔ Examples.Toy.clamp := Iff.rfl
example : gcd ↔ Examples.Toy.gcd := Iff.rfl
example : sumTo ↔ Examples.Toy.sumTo := Iff.rfl

/-- A wrong sentence must not elaborate to the same claim (positive control for the check). -/
def clampSwapped : Prop := cl% (Examples.Toy.Lifted.module)
  For all 32 bit values x, lo, hi: clamp(x, lo, hi) returns
    hi if hi < x (signed), else (lo if x < lo (signed), else x)

#check_failure (Iff.rfl : clampSwapped ↔ Examples.Toy.clamp)

end CLProbe
