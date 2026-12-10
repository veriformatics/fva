import RecheckConsumer.Common

/-!
# fvdep's kernel phase (a69c26c77fd7)

`tool/FvdepCore/Judge/Kernel.lean` K1–K3 (argv, environment, status table, nanoda's config),
`Judge/Profile.lean` `v1` (pins, deadlines, threads) and `Sandbox.lean` T3 (the default step
limits) as package data; the status rules = C13's fvdep row (split capture, no match = crash).
-/

namespace RecheckConsumer.Fvdep

open FvaRecheck RecheckConsumer

def leanAccept : String := "Lean default kernel accepts the solution\n"

/-- K2's table: an accept needs exactly the kernel's accept output with both streams whole. -/
def rules : String → List Rule
  | "leanchecker" =>
    [{ exits := [0], yields := .accept,
       tests := [.eq .out .whole (bytes leanAccept), .eq .err .whole [], .complete .out,
         .complete .err] },
     { exits := [1], yields := .reject,
       tests := [.prefixAny .out .whole [bytes "Lean default kernel rejects the solution: ",
         bytes (leanAccept ++ "Quotient post-check rejects the solution: ")]] }]
  | "con-leche" =>
    [{ exits := [0], yields := .accept,
       tests := [.digitsBetween .out .whole (bytes "con-leche: accepted ")
           (bytes " declarations (--verified)\n"),
         .eq .err .whole [], .complete .out, .complete .err] },
     { exits := [1], yields := .reject,
       tests := [.prefixAny .err .whole [bytes "con-leche: invalid:"]] },
     { exits := [2], tests := [.prefixAny .err .whole [bytes "con-leche: not implemented yet:"]],
       yields := .decline { source := .select .err .firstLine, cutLast := some " t=",
                            cap := some 1024 } }]
  | "nanoda" =>
    [{ exits := [0], yields := .accept,
       tests := [.eq .out .whole [], .eq .err .whole [], .complete .out, .complete .err] },
     { exits := [1], yields := .reject,
       tests := [.prefixAny .err .whole [bytes "Error: export file declares unpermitted axiom"]] }]
  | _ => []

/-- K3: nanoda's configuration (canonical JSON: members in byte order, `num_threads` = its 2
workers). -/
def nanodaConfig : List Piece :=
  [.lit "{\"export_file_path\":\"", .exportPath,
   .lit ("\",\"nat_extension\":true,\"num_threads\":2,\"permitted_axioms\":" ++ axiomsJson ++
     ",\"string_extension\":true,\"unpermitted_axiom_hard_error\":true,\"use_stdin\":false}")]

/-- Address space per kernel: fvdep runs its kernels uncapped; the package requires a cap = M8
over e2 on the proof host (contract v2.4: VmPeak 3.36 / 5.39 / 0.23 GiB at 4 / 6 / 3 threads;
fvdep pins no thread count, so another host or export re-measures). -/
def asBytes : String → Nat
  | "leanchecker" => 5 * GiB
  | "con-leche" => 7 * GiB
  | "nanoda" => 2 * GiB
  | _ => 0

/-- One kernel: T3's default step limits (keep 64 KiB per stream, files `workBytes / 8` = 128 MiB,
`/tmp` 256 MiB), its deadline with no grace, `LEAN_ABORT_ON_PANIC=1` alone. -/
def kernel (id lineage bin sha : String) (libs : List (Loc × String)) (argv : List (List Piece))
    (config : Option (List Piece)) (deadline : Nat) : Kernel :=
  let lim : Limits :=
    { deadlineMs := deadline * 1000, graceMs := none, asBytes := asBytes id, stack := .default,
      outputBytes := 128 * MiB, keepBytes := 64 * KiB, tmpBytes := 256 * MiB }
  { id, lineage, exe := .sysroot s!"bin/{bin}", pins := (.sysroot s!"bin/{bin}", sha) :: libs,
    argv, config, env := [("LEAN_ABORT_ON_PANIC", "1")], capture := .split, proof := lim,
    canary := lim, rules := rules id }

/-- `v1`'s kernels (fvdep's `lean` = `leanchecker`), serial. -/
def profile : Profile :=
  { kernels :=
      [kernel "leanchecker" "lean" "leanchecker"
         "12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6" leancheckerLibs
         [[.lit "--from-export"], [.exportPath]] none 89,
       kernel "con-leche" "con" "con-leche"
         "23a32522ea2c79f4ec8b48916272b37a423bda171e57cd83cfcf142eec50e621" []
         [[.lit "--verified"], [.lit "--jobs=2"], [.exportPath]] none 71,
       kernel "nanoda" "nanoda" "nanoda_bin"
         "cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5" []
         [[.configPath]] (some nanodaConfig) 60]
    proofJobs := 1, canaryJobs := 1 }

def tool : Tool :=
  { name := "fvdep", pin := "a69c26c77fd7", profile,
    selected := ["leanchecker", "con-leche", "nanoda"], policy := .fvdep }

end RecheckConsumer.Fvdep
