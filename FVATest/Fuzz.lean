import FVA.Tool.Lift
import FVA.Tool.Blob
import FVA.Tool.Codex
import FVA.Tool.Pack
import FVATest.Fuzz.Mutate
import FVA.Json
import FVA.Trust.Profile
import FvaRecheck.Records
import FvaRecheck.Cache
import FvaRecheck.Regex

/-!
# Fuzz entries (D70): FVA's readers of untrusted bytes, as `fva` runs them

Each entry takes the input bytes and returns 0 (handled) or 1 (cleanly rejected); a panic
(`LEAN_ABORT_ON_PANIC=1`), a stack overflow or a memory blowup is the finding. The decoder's
results are fixed by theorems; the compiled code's depth, memory and time on hostile input are
not, nor is the glue around it. Drivers: `scripts/fuzz-build` (libFuzzer, coverage on FVA's own
modules), `fvafuzz TARGET FILE…` (replay; the gate's `fuzz-replay` step).
-/

namespace FVA.Test.Fuzz

open Lean

/-- `fva lift`: decode, then render the lifted module, monolithic and chunked (a test policy
small inputs reach: the default threshold is 128 KiB of code). -/
@[export fva_fuzz_lift]
def lift (bs : ByteArray) : UInt32 :=
  match FVA.Wasm.Decode.decode (FVA.Tool.packBytes bs) bs.size with
  | .ok m =>
    if (FVA.Tool.Lift.file "Fuzz" bs m "fuzz.wasm").isEmpty ||
        (FVA.Tool.Lift.file "Fuzz" bs m "fuzz.wasm" { threshold := 0, target := 64 }).isEmpty
    then 1 else 0
  | .error _ => 1

/-- `fva blob` (and `fva certify`, which writes its input and output files through it). -/
@[export fva_fuzz_blob]
def blob (bs : ByteArray) : UInt32 :=
  if (FVA.Tool.Blob.file "Fuzz" bs "fuzz.bin").isEmpty then 1 else 0

/-- `codex app-server` replies as `fva explain` reads them: each line classified, an agent
message's text parsed as the reply JSON. -/
@[export fva_fuzz_codex]
def codex (bs : ByteArray) : UInt32 := Id.run do
  let some text := String.fromUTF8? bs | return 1
  let mut rc := 0
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match FVA.Tool.Codex.Line.parse line with
    | .ok (.message m) =>
      if let some t := FVA.Tool.Codex.agentText m then
        unless (FVA.parseJson t).isOk do rc := 1
    | .ok _ => pure ()
    | .error _ => rc := 1
  return rc

/-- The bytes of `bs` from `i` to its next NUL byte (or its end) + the index past that NUL. -/
def cut (bs : ByteArray) (i : Nat) : ByteArray × Nat := Id.run do
  let mut j := i
  while j < bs.size && bs[j]! != 0 do j := j + 1
  return (bs.extract i j, j + 1)

/-- The re-check runner's records of a kernel run (U41, `FvaRecheck.endOf`: the status stream's
JSON records, the supervisor's lines, the kernel's first stderr line): byte 0 = the supervisor's
exit status, then STATUS, SUP + the kernel's stderr, separated by NUL bytes. -/
@[export fva_fuzz_records]
def records (bs : ByteArray) : UInt32 :=
  let rc := if bs.size == 0 then 0 else bs[0]!.toNat
  let (status, i) := cut bs 1
  let (sup, j) := cut bs i
  match FvaRecheck.endOf rc status sup (bs.extract j bs.size) with
  | .protocol _ => 1
  | _ => 0

/-- The key the cache target's entries are read under (the seeds' key). -/
def cacheKey : String := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-- The canary status cache's entries as the runner reads them (U41, `FvaRecheck.Cache.decode`; a
miss = cleanly rejected). -/
@[export fva_fuzz_cache]
def cache (bs : ByteArray) : UInt32 :=
  if (FvaRecheck.Cache.decode cacheKey bs).isSome then 0 else 1

/-- A kernel's output under fva's status rules, as the runner classifies it (U41,
`FvaRecheck.classifyWhy` with its regex search, each kernel's rules): byte 0 = the exit code,
byte 1's low bit = the stream complete, then the merged capture. -/
@[export fva_fuzz_classify]
def classify (bs : ByteArray) : UInt32 :=
  let code := if bs.size == 0 then 0 else bs[0]!.toNat
  let complete := bs.size < 2 || bs[1]! % 2 == 1
  let o : FvaRecheck.Obs :=
    { «end» := .exited code, out := { bytes := (bs.extract 2 bs.size).toList, complete },
      err := { bytes := [], complete := true } }
  let rules (k : FVA.Trust.KernelDef) := FVA.Trust.rulesFor k.declineOn
  if FVA.Trust.kernelDefs.all fun k =>
      (FvaRecheck.classifyWhy FvaRecheck.Regex.searchBytes (rules k) o).1.isSome
  then 0 else 1

/-- The entry for a target name. -/
def entry : String → Option (ByteArray → UInt32)
  | "lift" => some lift
  | "blob" => some blob
  | "codex" => some codex
  | "records" => some records
  | "cache" => some cache
  | "classify" => some classify
  | _ => none

/-- Every target name, in replay order. -/
def targets : List String := ["lift", "blob", "codex", "records", "cache", "classify"]

end FVA.Test.Fuzz
