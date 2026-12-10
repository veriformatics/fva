import RecheckConsumer

/-! `recheckConsumer run TOOL EXPORT SHA256 SYSROOT CONTROLS OUT` (`scripts/recheck-consumers`). -/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["run", tool, exp, sha, sysroot, controls, out] =>
    RecheckConsumer.runTool tool exp sha sysroot controls out
  | _ =>
    IO.eprintln "usage: recheckConsumer run TOOL EXPORT SHA256 SYSROOT CONTROLS OUT"
    return 2
