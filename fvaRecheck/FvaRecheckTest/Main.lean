import FvaRecheckTest

open FvaRecheckTest

def main : IO UInt32 := do
  let named := (← Policy.run) + (← Scale.run)
  let oracle := (← Oracle.selfCheck) + (← Oracle.regexCheck)
  IO.println s!"Oracle checks: {oracle} failed"
  let spike ← Spike.run
  let accept ← Accept.run
  IO.println s!"SPIKE| total disagreements: {spike}"
  return if named == 0 && oracle == 0 && spike == 0 && accept == 0 then 0 else 1
