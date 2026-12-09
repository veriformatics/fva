import FvaRecheckTest

open FvaRecheckTest

def main (args : List String) : IO UInt32 := do
  if let ["live-kernels", sysroot, good, bad] := args then return ← Live.kernels sysroot good bad
  let named := (← Policy.run) + (← Scale.run)
  let oracle := (← Oracle.selfCheck) + (← Oracle.regexCheck)
  IO.println s!"Oracle checks: {oracle} failed"
  let spike ← Spike.run
  let accept := (← Accept.run) + (← AcceptRun.run)
  let units := (← Units.run) + (← Live.run)
  IO.println s!"SPIKE| total disagreements: {spike}"
  return if named == 0 && oracle == 0 && spike == 0 && accept == 0 && units == 0 then 0 else 1
