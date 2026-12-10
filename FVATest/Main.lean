import FVATest.Basic
import FVA.Tool.Encode
import FVATest.Numeric
import FVATest.FloatDiff
import FVATest.Spec
import FVATest.RawExec
import FVATest.ValidRun
import FVATest.Valid
import FVATest.Trust
import FVATest.Explain
import FVATest.Witness
import FVATest.Props
import FVATest.AcceptRecheck
import FVATest.Profile
import FVATest.BaseLines
import FVATest.Measure

/-- Runtime checks (no arguments): the lakefile version matches `FVA.version`; the fixed-seed
property tests (`FVATest.Props`, D69); tester-11's U41 vectors (`FVATest.AcceptRecheck`).
`accept-recheck`: those vectors alone (the harness's planted-row check).
`reencode <in.wasm> <out.wasm>`: decode, then write the re-encoding (decoder differential, E2).
`lift-chunked <in.wasm> <out.lean> <ns> <threshold> <target>`: `fva lift`'s file under a test
chunking policy (U29c C2, `scripts/test-lift-chunks`).
`numeric <script.json>…`: run numeric test scripts (U3 E1); prints `name pass fail skip`.
`spec [--engine ref|machine] [--fuel N] <script.json>…`: run execution scripts on the optimized
machine (default) or the reference stepper; prints `engine <name> fuel <n>`, then per script
`name pass fail skip` + validation-category counts (U28e).
`validate <file.wasm>…`: print `file<TAB>valid|invalid|malformed|unsupported` per artifact.
`classify <file.wasm>…`: `file<TAB>p-prime|print-failed|<excluded classes><TAB>memories` (U28a E6).
`profile`: the support manifest `FVA.Profile` as JSON (U28a E7).
`base-lines`: comment-stripped code lines per `FVA/Spec/**` source + total (U28a E8; under
`lake env`).
`floatdiff <dir> <seed> <nBin> <nOther>`: write `f32.wast` + `f64.wast` (U3 E3). -/
def main : List String → IO UInt32
  | ["reencode", src, dst] => do
    let bs ← IO.FS.readBinFile src
    match FVA.Wasm.Decode.decode (FVA.Tool.packBytes bs) bs.size with
    | .ok m =>
      IO.FS.writeBinFile dst ⟨(FVA.Tool.Encode.module m).toArray⟩
      return 0
    | .error e =>
      IO.eprintln s!"fvatest reencode: {repr e}"
      return 1
  | ["lift-chunked", src, dst, ns, t, b] => do
    let bs ← IO.FS.readBinFile src
    match FVA.Wasm.Decode.decode (FVA.Tool.packBytes bs) bs.size, t.toNat?, b.toNat? with
    | .ok m, some t, some b =>
      IO.FS.writeFile dst (FVA.Tool.Lift.file ns bs m src { threshold := t, target := b })
      return 0
    | _, _, _ =>
      IO.eprintln "fvatest lift-chunked: an undecodable module or a non-numeric policy"
      return 2
  | "validate" :: files => FVA.Test.ValidRun.run files
  | "classify" :: files => FVA.Test.Profile.run files
  | ["base-lines"] => FVA.Test.BaseLines.run
  | ["profile"] => do
    IO.println FVA.Test.Profile.manifest.pretty
    return 0
  | "numeric" :: scripts => do
    let mut bad := false
    for path in scripts do
      let p : System.FilePath := path
      let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile p))
      let t ← FVA.Test.Numeric.runScript (p.parent.getD ".") json
      IO.println s!"{p.fileStem.getD path} {t.pass} {t.fail} {t.skip}"
      for f in t.failures.toList.take 10 do IO.println s!"  FAIL {f}"
      if t.fail > 0 then bad := true
    return if bad then 1 else 0
  | "spec" :: args => do
    let some (engine, fuel, scripts) := FVA.Test.Spec.parseArgs args | do
      IO.eprintln "usage: fvatest spec [--engine ref|machine] [--fuel N] SCRIPT.json…"
      return 2
    try
      IO.println s!"engine {engine.name} fuel {fuel}"
      let mut bad := false
      for path in scripts do
        let p : System.FilePath := path
        let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile p))
        let t ← FVA.Test.Spec.runScript (p.parent.getD ".") json fuel engine
        IO.println s!"{p.fileStem.getD path} {t.pass} {t.fail} {t.skip}"
        IO.println s!"validation {p.fileStem.getD path} {t.validation.summary}"
        for f in t.failures do IO.println s!"  FAIL {f}"
        if (← IO.getEnv "FVA_SPEC_SKIPS") == some "1" then
          for skip in t.skips do IO.println s!"  SKIP {skip}"
        if t.fail > 0 then bad := true
      return if bad then 1 else 0
    catch e =>
      IO.eprintln s!"fvatest spec: {e}"
      return 2
  | "measure" :: args => FVA.Test.Measure.main args
  | ["accept-recheck"] => do
    return if (← FVA.Test.AcceptRecheck.run) > 0 then 1 else 0
  | ["floatdiff", dir, seed, nBin, nOther] => do
    FVA.Test.FloatDiff.run dir seed.toNat!.toUInt64 nBin.toNat! nOther.toNat!
    return 0
  | [] => do
    let lake ← IO.FS.readFile "lakefile.toml"
    let want := s!"version = \"{FVA.version}\""
    if (lake.splitOn "\n").contains want then
      IO.println s!"fvatest: ok (version {FVA.version})"
      let props ← FVA.Test.Props.run
      -- tester-11's U41 acceptance vectors through fva's production code
      let failed ← FVA.Test.AcceptRecheck.run
      return if props != 0 then props else if failed > 0 then 1 else 0
    IO.eprintln s!"fvatest: lakefile.toml lacks {want}"
    return 1
  | args => do
    IO.eprintln s!"fvatest: unknown command {args}"
    return 2
