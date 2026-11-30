import FVA.Spec.Binary.Types

/-!
# Instructions in the binary format (reviewed spec)

Wasm 3.0 `5.3-binary.instructions` (SpecTec `859d3232`) restricted to P′. Opcodes without
immediates are listed as tables in the spec's order, so each entry can be checked against the
spec's listing line by line.
-/

namespace FVA.Wasm.Binary

open FVA.Wasm

/-- Block types (`Bblocktype`): `0x40`, a value type, or a non-negative `s33` type index. -/
def BlockTypeB : BlockType → List UInt8 → Prop
  | .empty, bs => bs = [0x40]
  | .val t, bs => ValTypeB t bs
  | .idx x, bs => SLeb 33 x bs

/-- Memory arguments (`Bmemarg`): flags `n:u32` then the offset `u64`; `n < 2^6` = the
alignment exponent, `2^6 ≤ n < 2^7` = alignment `n − 2^6` followed by a memory index `u32` (0 in
P′); larger flags are malformed. -/
def MemArgB (m : MemArg) (bs : List UInt8) : Prop :=
  m.align < 2 ^ 6 ∧
    ((∃ b₁ b₂, ULeb 32 m.align b₁ ∧ ULeb 64 m.offset b₂ ∧ bs = b₁ ++ b₂) ∨
     (∃ b₁ b₀ b₂, ULeb 32 (m.align + 2 ^ 6) b₁ ∧ ULeb 32 0 b₀ ∧ ULeb 64 m.offset b₂ ∧
       bs = b₁ ++ b₀ ++ b₂))

/-- Signed LEB value of an integer constant, as its two's-complement bits of width `w`. -/
def constBits (w : Width) (n : Int) : Nat :=
  match w with
  | .w32 => (n % 2 ^ 32).toNat
  | .w64 => (n % 2 ^ 64).toNat

/-- One-byte opcodes without immediates (`Binstr`; numeric `0x45`–`0xC4`). -/
def plainOps : List (UInt8 × Instr) :=
  [ (0x00, .unreachable), (0x01, .nop), (0x0A, .throwRef), (0x0F, .return_), (0x1A, .drop),
    (0x1B, .select none), (0xD1, .refIsNull), (0xD3, .refEq), (0xD4, .refAsNonNull),
    (0x45, .itestEqz .w32), (0x46, .irelop .w32 .eq), (0x47, .irelop .w32 .ne),
    (0x48, .irelop .w32 (.lt .s)), (0x49, .irelop .w32 (.lt .u)),
    (0x4A, .irelop .w32 (.gt .s)), (0x4B, .irelop .w32 (.gt .u)),
    (0x4C, .irelop .w32 (.le .s)), (0x4D, .irelop .w32 (.le .u)),
    (0x4E, .irelop .w32 (.ge .s)), (0x4F, .irelop .w32 (.ge .u)),
    (0x50, .itestEqz .w64), (0x51, .irelop .w64 .eq), (0x52, .irelop .w64 .ne),
    (0x53, .irelop .w64 (.lt .s)), (0x54, .irelop .w64 (.lt .u)),
    (0x55, .irelop .w64 (.gt .s)), (0x56, .irelop .w64 (.gt .u)),
    (0x57, .irelop .w64 (.le .s)), (0x58, .irelop .w64 (.le .u)),
    (0x59, .irelop .w64 (.ge .s)), (0x5A, .irelop .w64 (.ge .u)),
    (0x5B, .frelop .w32 .eq), (0x5C, .frelop .w32 .ne), (0x5D, .frelop .w32 .lt),
    (0x5E, .frelop .w32 .gt), (0x5F, .frelop .w32 .le), (0x60, .frelop .w32 .ge),
    (0x61, .frelop .w64 .eq), (0x62, .frelop .w64 .ne), (0x63, .frelop .w64 .lt),
    (0x64, .frelop .w64 .gt), (0x65, .frelop .w64 .le), (0x66, .frelop .w64 .ge),
    (0x67, .iunop .w32 .clz), (0x68, .iunop .w32 .ctz), (0x69, .iunop .w32 .popcnt),
    (0x6A, .ibinop .w32 .add), (0x6B, .ibinop .w32 .sub), (0x6C, .ibinop .w32 .mul),
    (0x6D, .ibinop .w32 (.div .s)), (0x6E, .ibinop .w32 (.div .u)),
    (0x6F, .ibinop .w32 (.rem .s)), (0x70, .ibinop .w32 (.rem .u)),
    (0x71, .ibinop .w32 .and), (0x72, .ibinop .w32 .or), (0x73, .ibinop .w32 .xor),
    (0x74, .ibinop .w32 .shl), (0x75, .ibinop .w32 (.shr .s)), (0x76, .ibinop .w32 (.shr .u)),
    (0x77, .ibinop .w32 .rotl), (0x78, .ibinop .w32 .rotr),
    (0x79, .iunop .w64 .clz), (0x7A, .iunop .w64 .ctz), (0x7B, .iunop .w64 .popcnt),
    (0x7C, .ibinop .w64 .add), (0x7D, .ibinop .w64 .sub), (0x7E, .ibinop .w64 .mul),
    (0x7F, .ibinop .w64 (.div .s)), (0x80, .ibinop .w64 (.div .u)),
    (0x81, .ibinop .w64 (.rem .s)), (0x82, .ibinop .w64 (.rem .u)),
    (0x83, .ibinop .w64 .and), (0x84, .ibinop .w64 .or), (0x85, .ibinop .w64 .xor),
    (0x86, .ibinop .w64 .shl), (0x87, .ibinop .w64 (.shr .s)), (0x88, .ibinop .w64 (.shr .u)),
    (0x89, .ibinop .w64 .rotl), (0x8A, .ibinop .w64 .rotr),
    (0x8B, .funop .w32 .abs), (0x8C, .funop .w32 .neg), (0x8D, .funop .w32 .ceil),
    (0x8E, .funop .w32 .floor), (0x8F, .funop .w32 .trunc), (0x90, .funop .w32 .nearest),
    (0x91, .funop .w32 .sqrt), (0x92, .fbinop .w32 .add), (0x93, .fbinop .w32 .sub),
    (0x94, .fbinop .w32 .mul), (0x95, .fbinop .w32 .div), (0x96, .fbinop .w32 .min),
    (0x97, .fbinop .w32 .max), (0x98, .fbinop .w32 .copysign),
    (0x99, .funop .w64 .abs), (0x9A, .funop .w64 .neg), (0x9B, .funop .w64 .ceil),
    (0x9C, .funop .w64 .floor), (0x9D, .funop .w64 .trunc), (0x9E, .funop .w64 .nearest),
    (0x9F, .funop .w64 .sqrt), (0xA0, .fbinop .w64 .add), (0xA1, .fbinop .w64 .sub),
    (0xA2, .fbinop .w64 .mul), (0xA3, .fbinop .w64 .div), (0xA4, .fbinop .w64 .min),
    (0xA5, .fbinop .w64 .max), (0xA6, .fbinop .w64 .copysign),
    (0xA7, .cvtop .wrap),
    (0xA8, .cvtop (.trunc .w32 .w32 .s)), (0xA9, .cvtop (.trunc .w32 .w32 .u)),
    (0xAA, .cvtop (.trunc .w32 .w64 .s)), (0xAB, .cvtop (.trunc .w32 .w64 .u)),
    (0xAC, .cvtop (.extend .s)), (0xAD, .cvtop (.extend .u)),
    (0xAE, .cvtop (.trunc .w64 .w32 .s)), (0xAF, .cvtop (.trunc .w64 .w32 .u)),
    (0xB0, .cvtop (.trunc .w64 .w64 .s)), (0xB1, .cvtop (.trunc .w64 .w64 .u)),
    (0xB2, .cvtop (.convert .w32 .w32 .s)), (0xB3, .cvtop (.convert .w32 .w32 .u)),
    (0xB4, .cvtop (.convert .w32 .w64 .s)), (0xB5, .cvtop (.convert .w32 .w64 .u)),
    (0xB6, .cvtop .demote),
    (0xB7, .cvtop (.convert .w64 .w32 .s)), (0xB8, .cvtop (.convert .w64 .w32 .u)),
    (0xB9, .cvtop (.convert .w64 .w64 .s)), (0xBA, .cvtop (.convert .w64 .w64 .u)),
    (0xBB, .cvtop .promote),
    (0xBC, .cvtop (.reinterpret .w32 true)), (0xBD, .cvtop (.reinterpret .w64 true)),
    (0xBE, .cvtop (.reinterpret .w32 false)), (0xBF, .cvtop (.reinterpret .w64 false)),
    (0xC0, .iunop .w32 .extend8s), (0xC1, .iunop .w32 .extend16s),
    (0xC2, .iunop .w64 .extend8s), (0xC3, .iunop .w64 .extend16s),
    (0xC4, .iunop .w64 .extend32s) ]

/-- `0xFC`-prefixed opcodes (sub-opcode is a `u32`) without immediates: saturating truncation. -/
def fcPlainOps : List (Nat × Instr) :=
  [ (0, .cvtop (.truncSat .w32 .w32 .s)), (1, .cvtop (.truncSat .w32 .w32 .u)),
    (2, .cvtop (.truncSat .w32 .w64 .s)), (3, .cvtop (.truncSat .w32 .w64 .u)),
    (4, .cvtop (.truncSat .w64 .w32 .s)), (5, .cvtop (.truncSat .w64 .w32 .u)),
    (6, .cvtop (.truncSat .w64 .w64 .s)), (7, .cvtop (.truncSat .w64 .w64 .u)) ]

/-- Load/store opcodes with a `memarg`; the function builds the instruction. -/
def memOps : List (UInt8 × (MemArg → Instr)) :=
  [ (0x28, .load .i32), (0x29, .load .i64), (0x2A, .load .f32), (0x2B, .load .f64),
    (0x2C, .loadPacked .w32 .p8 .s), (0x2D, .loadPacked .w32 .p8 .u),
    (0x2E, .loadPacked .w32 .p16 .s), (0x2F, .loadPacked .w32 .p16 .u),
    (0x30, .loadPacked .w64 .p8 .s), (0x31, .loadPacked .w64 .p8 .u),
    (0x32, .loadPacked .w64 .p16 .s), (0x33, .loadPacked .w64 .p16 .u),
    (0x34, .loadPacked .w64 .p32 .s), (0x35, .loadPacked .w64 .p32 .u),
    (0x36, .store .i32), (0x37, .store .i64), (0x38, .store .f32), (0x39, .store .f64),
    (0x3A, .storePacked .w32 .p8), (0x3B, .storePacked .w32 .p16),
    (0x3C, .storePacked .w64 .p8), (0x3D, .storePacked .w64 .p16),
    (0x3E, .storePacked .w64 .p32) ]

/-- One-byte opcodes taking one `u32` index (variable instructions, `table.get/set`,
`ref.func`, calls by index or type, branches, `throw`). -/
def idxOps : List (UInt8 × (Nat → Instr)) :=
  [ (0x08, .throw), (0x0C, .br), (0x0D, .brIf), (0x10, .call), (0x12, .returnCall),
    (0x14, .callRef), (0x15, .returnCallRef), (0xD2, .refFunc), (0xD5, .brOnNull),
    (0xD6, .brOnNonNull),
    (0x20, .localGet), (0x21, .localSet), (0x22, .localTee),
    (0x23, .globalGet), (0x24, .globalSet), (0x25, .tableGet), (0x26, .tableSet) ]

/-- `0xFC`-prefixed table opcodes taking one `u32` index. -/
def fcIdxOps : List (Nat × (Nat → Instr)) :=
  [ (9, .dataDrop), (13, .elemDrop), (15, .tableGrow), (16, .tableSize), (17, .tableFill) ]

/-- `0xFB`-prefixed opcodes without immediates (3.0 `Binstr/array`, `/extern`, `/i31`). -/
def fbPlainOps : List (Nat × Instr) :=
  [ (15, .arrayLen), (26, .anyConvertExtern), (27, .externConvertAny), (28, .refI31),
    (29, .i31Get .s), (30, .i31Get .u) ]

/-- `0xFB`-prefixed opcodes taking one `u32` index (a type index). -/
def fbIdxOps : List (Nat × (Nat → Instr)) :=
  [ (0, .structNew), (1, .structNewDefault), (6, .arrayNew), (7, .arrayNewDefault),
    (11, .arrayGet none), (12, .arrayGet (some .s)), (13, .arrayGet (some .u)), (14, .arraySet),
    (16, .arrayFill) ]

/-- `0xFB`-prefixed opcodes taking two `u32` immediates (a type index, then a field index, a
count, a segment index or a second type index). -/
def fbIdx2Ops : List (Nat × (Nat → Nat → Instr)) :=
  [ (2, .structGet none), (3, .structGet (some .s)), (4, .structGet (some .u)), (5, .structSet),
    (8, .arrayNewFixed), (9, .arrayNewData), (10, .arrayNewElem), (17, .arrayCopy),
    (18, .arrayInitData), (19, .arrayInitElem) ]

/-- A cast's flags byte (`Bcastop`): bit 0 = the source type nullable, bit 1 = the target's. -/
def castByte (n₁ n₂ : Bool) : UInt8 := (if n₁ then 1 else 0) + (if n₂ then 2 else 0)

/-- `try_table` handler clauses (`Bcatch`). -/
def CatchB : Catch → List UInt8 → Prop
  | .tag x l, bs => ∃ b₁ b₂, ULeb 32 x b₁ ∧ ULeb 32 l b₂ ∧ bs = 0x00 :: b₁ ++ b₂
  | .tagRef x l, bs => ∃ b₁ b₂, ULeb 32 x b₁ ∧ ULeb 32 l b₂ ∧ bs = 0x01 :: b₁ ++ b₂
  | .all l, bs => ∃ b, ULeb 32 l b ∧ bs = 0x02 :: b
  | .allRef l, bs => ∃ b, ULeb 32 l b ∧ bs = 0x03 :: b

mutual

/-- `InstrB i bs`: the bytes `bs` encode the instruction `i`. -/
inductive InstrB : Instr → List UInt8 → Prop where
  | plain {i : Instr} {op : UInt8} (h : (op, i) ∈ plainOps) : InstrB i [op]
  | fcPlain {i : Instr} {n : Nat} {b : List UInt8} (h : (n, i) ∈ fcPlainOps) (hn : ULeb 32 n b) :
      InstrB i (0xFC :: b)
  | fbPlain {i : Instr} {n : Nat} {b : List UInt8} (h : (n, i) ∈ fbPlainOps) (hn : ULeb 32 n b) :
      InstrB i (0xFB :: b)
  | fbIdx {mk : Nat → Instr} {n x : Nat} {b₁ b₂ : List UInt8} (h : (n, mk) ∈ fbIdxOps)
      (hn : ULeb 32 n b₁) (hx : ULeb 32 x b₂) : InstrB (mk x) (0xFB :: b₁ ++ b₂)
  | fbIdx2 {mk : Nat → Nat → Instr} {n x y : Nat} {b₁ b₂ b₃ : List UInt8}
      (h : (n, mk) ∈ fbIdx2Ops) (hn : ULeb 32 n b₁) (hx : ULeb 32 x b₂) (hy : ULeb 32 y b₃) :
      InstrB (mk x y) (0xFB :: b₁ ++ b₂ ++ b₃)
  /-- `0xFB 20:u32 ht` = `ref.test (ref ht)`, `0xFB 21:u32 ht` = `ref.test (ref null ht)`. -/
  | refTest {null : Bool} {ht : HeapType} {b₁ b₂ : List UInt8}
      (hn : ULeb 32 (if null then 21 else 20) b₁) (h : HeapTypeB ht b₂) :
      InstrB (.refTest ⟨null, ht⟩) (0xFB :: b₁ ++ b₂)
  /-- `0xFB 22:u32 ht` = `ref.cast (ref ht)`, `0xFB 23:u32 ht` = `ref.cast (ref null ht)`. -/
  | refCast {null : Bool} {ht : HeapType} {b₁ b₂ : List UInt8}
      (hn : ULeb 32 (if null then 23 else 22) b₁) (h : HeapTypeB ht b₂) :
      InstrB (.refCast ⟨null, ht⟩) (0xFB :: b₁ ++ b₂)
  /-- `0xFB 24:u32 castop l ht₁ ht₂` = `br_on_cast l (ref null₁? ht₁) (ref null₂? ht₂)`. -/
  | brOnCast {l : Nat} {n₁ n₂ : Bool} {h₁ h₂ : HeapType} {b₁ b₂ b₃ b₄ : List UInt8}
      (hn : ULeb 32 24 b₁) (hl : ULeb 32 l b₂) (hh₁ : HeapTypeB h₁ b₃) (hh₂ : HeapTypeB h₂ b₄) :
      InstrB (.brOnCast l ⟨n₁, h₁⟩ ⟨n₂, h₂⟩) (0xFB :: b₁ ++ [castByte n₁ n₂] ++ b₂ ++ b₃ ++ b₄)
  /-- `0xFB 25:u32 castop l ht₁ ht₂` = `br_on_cast_fail l (ref null₁? ht₁) (ref null₂? ht₂)`. -/
  | brOnCastFail {l : Nat} {n₁ n₂ : Bool} {h₁ h₂ : HeapType} {b₁ b₂ b₃ b₄ : List UInt8}
      (hn : ULeb 32 25 b₁) (hl : ULeb 32 l b₂) (hh₁ : HeapTypeB h₁ b₃) (hh₂ : HeapTypeB h₂ b₄) :
      InstrB (.brOnCastFail l ⟨n₁, h₁⟩ ⟨n₂, h₂⟩)
        (0xFB :: b₁ ++ [castByte n₁ n₂] ++ b₂ ++ b₃ ++ b₄)
  | mem {mk : MemArg → Instr} {op : UInt8} {m : MemArg} {b : List UInt8}
      (h : (op, mk) ∈ memOps) (hm : MemArgB m b) : InstrB (mk m) (op :: b)
  | idx {mk : Nat → Instr} {op : UInt8} {x : Nat} {b : List UInt8}
      (h : (op, mk) ∈ idxOps) (hx : ULeb 32 x b) : InstrB (mk x) (op :: b)
  | fcIdx {mk : Nat → Instr} {n x : Nat} {b₁ b₂ : List UInt8}
      (h : (n, mk) ∈ fcIdxOps) (hn : ULeb 32 n b₁) (hx : ULeb 32 x b₂) :
      InstrB (mk x) (0xFC :: b₁ ++ b₂)
  /-- `0x02 bt instr* 0x0B`. -/
  | block {bt : BlockType} {body : List Instr} {b₁ b₂ : List UInt8}
      (ht : BlockTypeB bt b₁) (hb : InstrsB body b₂) :
      InstrB (.block bt body) ([0x02] ++ b₁ ++ b₂ ++ [0x0B])
  /-- `0x03 bt instr* 0x0B`. -/
  | loop {bt : BlockType} {body : List Instr} {b₁ b₂ : List UInt8}
      (ht : BlockTypeB bt b₁) (hb : InstrsB body b₂) :
      InstrB (.loop bt body) ([0x03] ++ b₁ ++ b₂ ++ [0x0B])
  /-- `0x04 bt instr* 0x0B` (empty else branch). -/
  | ifNoElse {bt : BlockType} {thn : List Instr} {b₁ b₂ : List UInt8}
      (ht : BlockTypeB bt b₁) (hb : InstrsB thn b₂) :
      InstrB (.if_ bt thn []) ([0x04] ++ b₁ ++ b₂ ++ [0x0B])
  /-- `0x04 bt instr* 0x05 instr* 0x0B`. -/
  | ifElse {bt : BlockType} {thn els : List Instr} {b₁ b₂ b₃ : List UInt8}
      (ht : BlockTypeB bt b₁) (hb : InstrsB thn b₂) (he : InstrsB els b₃) :
      InstrB (.if_ bt thn els) ([0x04] ++ b₁ ++ b₂ ++ [0x05] ++ b₃ ++ [0x0B])
  /-- `0x1F bt catch*:vec(catch) instr* 0x0B`. -/
  | tryTable {bt : BlockType} {cs : List Catch} {body : List Instr} {b₁ b₂ b₃ : List UInt8}
      (ht : BlockTypeB bt b₁) (hc : Vec CatchB cs b₂) (hb : InstrsB body b₃) :
      InstrB (.tryTable bt cs body) ([0x1F] ++ b₁ ++ b₂ ++ b₃ ++ [0x0B])
  /-- `0x0E l*:vec(labelidx) l:labelidx`. -/
  | brTable {ls : List Nat} {l : Nat} {b₁ b₂ : List UInt8}
      (hs : Vec (ULeb 32) ls b₁) (hl : ULeb 32 l b₂) :
      InstrB (.brTable ls l) ([0x0E] ++ b₁ ++ b₂)
  /-- `0x11 y:typeidx x:tableidx` is `call_indirect x y`. -/
  | callIndirect {x y : Nat} {b₁ b₂ : List UInt8} (hy : ULeb 32 y b₁) (hx : ULeb 32 x b₂) :
      InstrB (.callIndirect x y) ([0x11] ++ b₁ ++ b₂)
  /-- `0x13 y:typeidx x:tableidx` is `return_call_indirect x y`. -/
  | returnCallIndirect {x y : Nat} {b₁ b₂ : List UInt8} (hy : ULeb 32 y b₁)
      (hx : ULeb 32 x b₂) : InstrB (.returnCallIndirect x y) ([0x13] ++ b₁ ++ b₂)
  /-- `0x1C t*:vec(valtype)`. -/
  | selectT {ts : List ValType} {b : List UInt8} (h : Vec ValTypeB ts b) :
      InstrB (.select (some ts)) (0x1C :: b)
  /-- `0xD0 ht:heaptype`. -/
  | refNull {ht : HeapType} {b : List UInt8} (h : HeapTypeB ht b) :
      InstrB (.refNull ht) (0xD0 :: b)
  /-- `0x3F x:memidx` (memory 0 in P′). -/
  | memorySize {b : List UInt8} (hx : ULeb 32 0 b) : InstrB .memorySize (0x3F :: b)
  /-- `0x40 x:memidx`. -/
  | memoryGrow {b : List UInt8} (hx : ULeb 32 0 b) : InstrB .memoryGrow (0x40 :: b)
  /-- `0xFC 8:u32 y:dataidx x:memidx` is `memory.init y`. -/
  | memoryInit {y : Nat} {b₁ b₂ b₃ : List UInt8} (hn : ULeb 32 8 b₁) (hy : ULeb 32 y b₂)
      (hx : ULeb 32 0 b₃) : InstrB (.memoryInit y) ([0xFC] ++ b₁ ++ b₂ ++ b₃)
  /-- `0xFC 10:u32 x₁:memidx x₂:memidx`. -/
  | memoryCopy {b b₁ b₂ : List UInt8} (hn : ULeb 32 10 b) (h₁ : ULeb 32 0 b₁)
      (h₂ : ULeb 32 0 b₂) : InstrB .memoryCopy ([0xFC] ++ b ++ b₁ ++ b₂)
  /-- `0xFC 11:u32 x:memidx`. -/
  | memoryFill {b b₁ : List UInt8} (hn : ULeb 32 11 b) (hx : ULeb 32 0 b₁) :
      InstrB .memoryFill ([0xFC] ++ b ++ b₁)
  /-- `0xFC 12:u32 y:elemidx x:tableidx` is `table.init x y`. -/
  | tableInit {x y : Nat} {b₁ b₂ b₃ : List UInt8} (hn : ULeb 32 12 b₁) (hy : ULeb 32 y b₂)
      (hx : ULeb 32 x b₃) : InstrB (.tableInit x y) ([0xFC] ++ b₁ ++ b₂ ++ b₃)
  /-- `0xFC 14:u32 x:tableidx y:tableidx`. -/
  | tableCopy {x y : Nat} {b₁ b₂ b₃ : List UInt8} (hn : ULeb 32 14 b₁) (hx : ULeb 32 x b₂)
      (hy : ULeb 32 y b₃) : InstrB (.tableCopy x y) ([0xFC] ++ b₁ ++ b₂ ++ b₃)
  /-- `0x41 n:s32`. -/
  | i32Const {n : Int} {b : List UInt8} (h : SLeb 32 n b) :
      InstrB (.iconst .w32 (constBits .w32 n)) (0x41 :: b)
  /-- `0x42 n:s64`. -/
  | i64Const {n : Int} {b : List UInt8} (h : SLeb 64 n b) :
      InstrB (.iconst .w64 (constBits .w64 n)) (0x42 :: b)
  /-- `0x43 z:f32`. -/
  | f32Const {bits : Nat} {b : List UInt8} (h : FloatBits .w32 bits b) :
      InstrB (.fconst .w32 bits) (0x43 :: b)
  /-- `0x44 z:f64`. -/
  | f64Const {bits : Nat} {b : List UInt8} (h : FloatBits .w64 bits b) :
      InstrB (.fconst .w64 bits) (0x44 :: b)

/-- Concatenated instruction encodings (no terminator). -/
inductive InstrsB : List Instr → List UInt8 → Prop where
  | nil : InstrsB [] []
  | cons {i : Instr} {is : List Instr} {b₁ b₂ : List UInt8} (hi : InstrB i b₁)
      (hs : InstrsB is b₂) : InstrsB (i :: is) (b₁ ++ b₂)

end

/-- `expr`: instructions followed by `end` (`0x0B`) (`Bexpr`). -/
def ExprB (e : Expr) (bs : List UInt8) : Prop :=
  ∃ b, InstrsB e b ∧ bs = b ++ [0x0B]

end FVA.Wasm.Binary
