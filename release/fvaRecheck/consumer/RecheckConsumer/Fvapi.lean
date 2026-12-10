import RecheckConsumer.Common

/-!
# fvapi's kernel replay (2b5a9525a8c6)

`verify/profile.json` (kernels, arguments, pins, status maps, nanoda's config template, the 8 GiB
memory cap), `Fvapi/Verify/Replay/Process.lean` `runProcess` (environment, 2 s grace) and
`Decision.lean` `adaptStatus` (C13's fvapi row) as package data.
-/

namespace RecheckConsumer.Fvapi

open FvaRecheck RecheckConsumer

/-- `runProcess`'s environment. -/
def env : List (String × String) :=
  [("LEAN_STACK_SIZE_KB", "65536"), ("LEAN_NUM_THREADS", "2"), ("LEAN_IMPORT_WORKERS", "1"),
   ("LC_ALL", "C")]

/-- `adaptStatus` over the shipped map {0: accept, 1: reject}: a mapped reject whose stderr
matches the kernel's crash pattern is a crash. -/
def rules (crash : Option String) : List Rule :=
  [{ exits := [0], tests := [], yields := .accept }] ++
  (match crash with
   | some p => [{ exits := [1], tests := [.regex .err p], yields := .crash }]
   | none => []) ++
  [{ exits := [1], tests := [], yields := .reject }]

/-- nanoda's `config_template`, its `{axioms}` rendered (the standard three). -/
def nanodaConfig : List Piece :=
  [.lit "{\"use_stdin\":false,\"export_file_path\":\"", .exportPath,
   .lit ("\",\"permitted_axioms\":" ++ axiomsJson ++
     ",\"unpermitted_axiom_hard_error\":true,\"num_threads\":4,\"nat_extension\":true," ++
     "\"string_extension\":true}")]

/-- One kernel: 120 s, 2 s grace, 8 GiB; streams kept to 1 MiB (fvapi reads stderr whole: C11's
payload budget), `/tmp` 256 MiB. -/
def kernel (id lineage bin sha : String) (libs : List (Loc × String)) (argv : List (List Piece))
    (config : Option (List Piece) := none) (crash : Option String := none) : Kernel :=
  let lim : Limits :=
    { deadlineMs := 120000, graceMs := some 2000, asBytes := 8 * GiB, stack := .default,
      outputBytes := MiB, keepBytes := MiB, tmpBytes := 256 * MiB }
  { id, lineage, exe := .sysroot s!"bin/{bin}", pins := (.sysroot s!"bin/{bin}", sha) :: libs,
    argv, config, env, capture := .split, proof := lim, canary := lim, rules := rules crash }

/-- The profile's six kernels, in its order, serial. -/
def profile : Profile :=
  { kernels :=
      [kernel "leanchecker" "lean" "leanchecker"
         "12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6" leancheckerLibs
         [[.lit "--silent"], [.lit "--from-export"], [.exportPath]],
       kernel "leanchecker-paranoid" "lean" "leanchecker-paranoid"
         "ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274" []
         [[.lit "--silent"], [.lit "--from-export"], [.exportPath]],
       kernel "lean4lean" "lean" "lean4lean"
         "baaec030a70c78562ced2c75866ab0d2410e81ce680b835179ed16570ad5ef97" []
         [[.lit "--import"], [.exportPath]] (crash := some "deep recursion detected"),
       kernel "nanoda" "nanoda" "nanoda_bin"
         "cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5" []
         [[.configPath]] (config := some nanodaConfig),
       kernel "con-leche" "con" "con-leche"
         "23a32522ea2c79f4ec8b48916272b37a423bda171e57cd83cfcf142eec50e621" [] [[.exportPath]],
       kernel "con-ron" "con" "con-ron"
         "60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec" [] [[.exportPath]]]
    proofJobs := 1, canaryJobs := 1 }

def tool : Tool :=
  { name := "fvapi", pin := "2b5a9525a8c6", profile, selected := profile.kernels.map (·.id),
    policy := .fvapi }

end RecheckConsumer.Fvapi
