import FvaRecheckTest.Oracle.Obs

namespace FvaRecheckTest.Oracle

structure Checked where
  vector : Vector
  expected : Expect

def textObs (ending : End) (out err : String) (outComplete : Bool := true) (errComplete :
    Bool := true) : Obs :=
  ⟨ending, out.toUTF8, err.toUTF8, outComplete, errComplete⟩

def exitObs (n : Nat) (out err : String) (outComplete : Bool := true) (errComplete : Bool := true) :
    Obs :=
  textObs (.exited n) out err outComplete errComplete

private def checked (tool kernel source label : String) (o : Obs) (want : Expect) : Checked :=
  ⟨⟨tool, kernel, source ++ ": " ++ label, o⟩, want⟩

private def faSrc (line : Nat) (k label : String) :=
  checked "fva" k s!"FVATest/Trust.lean:{line} @ 78ac9174" label

private def depSrc (line : Nat) (k label : String) :=
  checked "fvdep" k s!"tool/Tests.lean:{line} @ a69c26c77fd7" label

private def faEdge (line : Nat) (k label : String) :=
  checked "fva" k s!"FVA/Trust/Replay.lean:{line} @ 78ac9174" label

private def depEdge (line : Nat) (k label : String) :=
  checked "fvdep" k s!"tool/FvdepCore/Judge/Kernel.lean:{line} @ a69c26c77fd7" label

private def apiEdge (line : Nat) (k label : String) :=
  checked "fvapi" k
      s!"Fvapi/Verify/Replay/Decision.lean:{line} @ 2b5a9525a8c6 / verify/profile.json" label

private def repeatChar (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

private def leanAcceptText : String := "Lean default kernel accepts the solution\n"

-- Source fixtures, mapped to the neutral record wherever it can express the observation.
-- fva's fake resource-message kernel is represented by lean4lean, which agrees on these inputs.
def fvaSourceCases : List Checked :=
  [faSrc 277 "lean4lean" "rc 0" (exitObs 0 "" "") (.status "accept" ""),
   faSrc 278 "lean4lean" "rc 1" (exitObs 1 "type mismatch\n" "") (.status "reject" ""),
   faSrc 280 "lean4lean" "rc 1 + resource message" (exitObs 1
       "uncaught exception: at X: (kernel) deep recursion detected, use set_option\n" "") (.status
       "decline" ""),
   faSrc 284 "lean4lean" "rc 2" (exitObs 2 "" "") (.status "decline" ""),
   faSrc 285 "lean4lean" "panic" (exitObs 101 "" "") (.status "crash" ""),
   faSrc 286 "lean4lean" "signal" (exitObs 139 "" "") (.status "crash" ""),
   faSrc 295 "lean4lean" "heartbeat limit" (exitObs 1
       "uncaught exception: at X: (kernel) deterministic timeout\n" "") (.status "decline" ""),
   faSrc 298 "lean4lean" "recursion limit" (exitObs 1
       "uncaught exception: at X: (kernel) deep recursion detected\n" "") (.status "decline" ""),
   faSrc 301 "lean4lean" "refutation" (exitObs 1
       "uncaught exception: at X: (kernel) declaration type mismatch\n" "") (.status "reject" ""),
   faSrc 306 "lean4lean" "declaration named like limit then refutation" (exitObs 1
       "deterministic timeout\nuncaught exception: at Y: (kernel) declaration type mismatch\n" "")
       (.status "reject" ""),
   faSrc 309 "lean4lean" "declaration name quoted in message" (exitObs 1 ("uncaught exception: " ++
       ("at «deterministic timeout»: (kernel) declaration type mismatch, '«deterministic " ++
           "timeout»' has type\n")) "") (.status "reject" ""),
   faSrc 313 "lean4lean" "marker inside name" (exitObs 1
       "uncaught exception: at «x: (kernel) unknown constant»: (kernel) declaration type mismatch\n"
       "") (.status "reject" ""),
   faSrc 316 "lean4lean" "exception without marker" (exitObs 1
       "uncaught exception: deep recursion detected\n" "") (.status "decline" ""),
   faSrc 338 "leanchecker" "canary reject" (exitObs 1 "" "") (.status "reject" ""),
   faSrc 289 "leanchecker" "timeout" (textObs .timedOut "" "") (.status "timeout" ""),
   faSrc 339 "leanchecker" "canary timeout" (textObs .timedOut "" "") (.status "timeout" "")]

def fvdepSourceCases : List Checked :=
  [depSrc 3420 "leanchecker" "lean accept" (exitObs 0 "Lean default kernel accepts the solution\n"
      "") (.status "accept" ""),
   depSrc 3421 "con-leche" "con accept" (exitObs 0
       "con-leche: accepted 3509 declarations (--verified)\n" "") (.status "accept" ""),
   depSrc 3423 "con-leche" "con zero count" (exitObs 0
       "con-leche: accepted 0 declarations (--verified)\n" "") (.status "accept" ""),
   depSrc 3425 "nanoda" "nanoda silent accept" (exitObs 0 "" "") (.status "accept" ""),
   depSrc 3429 "leanchecker" "accept plus quotient message" (exitObs 0
       "Lean default kernel accepts the solution\nQuotient post-check rejects the solution: e\n" "")
       (.status "crash" ""),
   depSrc 3431 "leanchecker" "missing accept LF" (exitObs 0
       "Lean default kernel accepts the solution" "") (.status "crash" ""),
   depSrc 3432 "leanchecker" "accept with stderr" (exitObs 0
       "Lean default kernel accepts the solution\n" "warning\n") (.status "crash" ""),
   depSrc 3433 "leanchecker" "truncated lean accept" (exitObs 0
       "Lean default kernel accepts the solution\n" "" false true) (.status "crash" ""),
   depSrc 3434 "leanchecker" "accept text rc1" (exitObs 1
       "Lean default kernel accepts the solution\n" "") (.status "crash" ""),
   depSrc 3435 "con-leche" "empty digit run" (exitObs 0
       "con-leche: accepted  declarations (--verified)\n" "") (.status "crash" ""),
   depSrc 3437 "con-leche" "negative digit run" (exitObs 0
       "con-leche: accepted -3 declarations (--verified)\n" "") (.status "crash" ""),
   depSrc 3439 "con-leche" "non-digit in run" (exitObs 0
       "con-leche: accepted 12a declarations (--verified)\n" "") (.status "crash" ""),
   depSrc 3441 "con-leche" "additional output" (exitObs 0
       "con-leche: accepted 7 declarations (--verified)\nx\n" "") (.status "crash" ""),
   depSrc 3443 "con-leche" "missing --verified" (exitObs 0 "con-leche: accepted 7 declarations\n"
       "") (.status "crash" ""),
   depSrc 3444 "con-leche" "truncated con accept" (exitObs 0
       "con-leche: accepted 7 declarations (--verified)\n" "" false true) (.status "crash" ""),
   depSrc 3446 "nanoda" "nanoda nonempty stdout" (exitObs 0 "x" "") (.status "crash" ""),
   depSrc 3447 "nanoda" "nanoda nonempty stderr" (exitObs 0 "" "x") (.status "crash" ""),
   depSrc 3448 "nanoda" "nanoda truncated" (exitObs 0 "" "" false true) (.status "crash" ""),
   depSrc 3449 "leanchecker" "lean no output" (exitObs 0 "" "") (.status "crash" ""),
   depSrc 3457 "leanchecker" "multiline rejection" (exitObs 1 ("Lean default kernel rejects the " ++
       ("solution: while replaying declaration 'KernelProbe.forged':\n(kernel) declaration type " ++
           ("mismatch, 'KernelProbe.forged' has type\n  True\nbut it is expected to have type\n " ++
               " False\n"))) "") (.status "reject" ""),
   depSrc 3458 "leanchecker" "truncated rejection" (exitObs 1 ("Lean default kernel rejects the " ++
       ("solution: while replaying declaration 'KernelProbe.forged':\n(kernel) declaration type " ++
           ("mismatch, 'KernelProbe.forged' has type\n  True\nbut it is expected to have type\n " ++
               " False\n"))) "" false true) (.status "reject" ""),
   depSrc 3459 "leanchecker" "rejection plus stderr" (exitObs 1 ("Lean default kernel rejects " ++
       ("the solution: while replaying declaration 'KernelProbe.forged':\n(kernel) declaration " ++
           ("type mismatch, 'KernelProbe.forged' has type\n  True\nbut it is expected to have " ++
               "type\n  False\n"))) "trailing\n") (.status "reject" ""),
   depSrc 3460 "leanchecker" "quotient rejection" (exitObs 1
       "Lean default kernel accepts the solution\nQuotient post-check rejects the solution: e\nf\n"
       "") (.status "reject" ""),
   depSrc 3462 "leanchecker" "unrecognized rejection" (exitObs 1 ""
       "uncaught exception: bad export\n") (.status "crash" ""),
   depSrc 3463 "leanchecker" "rejection text rc0" (exitObs 0 ("Lean default kernel rejects the " ++
       ("solution: while replaying declaration 'KernelProbe.forged':\n(kernel) declaration type " ++
           ("mismatch, 'KernelProbe.forged' has type\n  True\nbut it is expected to have type\n " ++
               " False\n"))) "") (.status "crash" ""),
   depSrc 3464 "leanchecker" "quotient without accept line" (exitObs 1
       "Quotient post-check rejects the solution: e\n" "") (.status "crash" ""),
   depSrc 3465 "con-leche" "con rejection" (exitObs 1 ""
       "con-leche: invalid: type mismatch t=0.0s\n") (.status "reject" ""),
   depSrc 3466 "con-leche" "con empty rejection" (exitObs 1 "" "") (.status "crash" ""),
   depSrc 3467 "con-leche" "con reject stdout" (exitObs 1 "con-leche: invalid: x\n" "") (.status
       "crash" ""),
   depSrc 3468 "nanoda" "nanoda rejection" (exitObs 1 ""
       "Error: export file declares unpermitted axiom \"sorryAx\"\n") (.status "reject" ""),
   depSrc 3470 "nanoda" "nanoda other error" (exitObs 1 "" "Error: something else\n") (.status
       "crash" ""),
   depSrc 3471 "nanoda" "nanoda panic" (exitObs 101 "" "thread 'main' panicked\n") (.status "crash"
       ""),
   depSrc 3480 "con-leche" "decline detail time1" (exitObs 2 ""
       "con-leche: not implemented yet: nested inductives t=0.1s\nmore\n") (.status "decline"
       "con-leche: not implemented yet: nested inductives"),
   depSrc 3482 "con-leche" "decline detail time2" (exitObs 2 ""
       "con-leche: not implemented yet: nested inductives t=2.7s\n") (.status "decline"
       "con-leche: not implemented yet: nested inductives"),
   depSrc 3483 "con-leche" "several time markers" (exitObs 2 ""
       "con-leche: not implemented yet: a t=1 b t=2\n") (.status "decline"
       "con-leche: not implemented yet: a t=1 b"),
   depSrc 3485 "con-leche" "first line" (exitObs 2 "" "con-leche: not implemented yet: x\nmore\n")
       (.status "decline" "con-leche: not implemented yet: x"),
   depSrc 3490 "con-leche" "time markers on two lines" (exitObs 2 ""
       "con-leche: not implemented yet: x t=1s\nsecond t=2s\n") (.status "decline"
       "con-leche: not implemented yet: x"),
   depSrc 3493 "con-leche" "decline missing message" (exitObs 2 "" "") (.status "crash" ""),
   depSrc 3494 "leanchecker" "decline other kernel" (exitObs 2 ""
       "con-leche: not implemented yet: x\n") (.status "crash" ""),
   depSrc 3495 "con-leche" "fuel exhausted" (exitObs 3 "" "con-leche: fuel exhausted\n") (.status
       "crash" ""),
   depSrc 3496 "con-leche" "decline rc3" (exitObs 3 "" "con-leche: not implemented yet: x\n")
       (.status "crash" ""),
   depSrc 3497 "con-leche" "decline rc1" (exitObs 1 "" "con-leche: not implemented yet: x\n")
       (.status "crash" ""),
   depSrc 3498 "con-leche" "decline stdout" (exitObs 2 "con-leche: not implemented yet: x\n" "")
       (.status "crash" ""),
   depSrc 3517 "leanchecker" "signal-shaped code" (exitObs 137
       "Lean default kernel accepts the solution\n" "") (.status "crash" ""),
   depSrc 3519 "leanchecker" "valid frame accept" (exitObs 0
       "Lean default kernel accepts the solution\n" "") (.status "accept" ""),
   depSrc 3486 "con-leche" "invalid byte on later line" ({ (exitObs 2 ""
       "con-leche: not implemented yet: π t=0.1s\n") with
       err := ("con-leche: not implemented yet: π t=0.1s\n".toUTF8.push 0xff).push 0x0a }) (.status
       "decline" "con-leche: not implemented yet: π"),
   depSrc 3491 "con-leche" "capped decline detail" (exitObs 2 ""
       ("con-leche: not implemented yet: " ++ repeatChar 2000 'y')) (.status "decline"
       ("con-leche: not implemented yet: " ++ repeatChar 989 'y' ++ "...")),
   depSrc 3506 "leanchecker" "setup before valid frame" (textObs (.setup "bwrap: x") leanAcceptText
       "") .infra,
   depSrc 3508 "leanchecker" "protocol before valid frame" (textObs (.protocol "two exit codes")
       leanAcceptText "") .infra,
   depSrc 3509 "nanoda" "timeout before invalid frame" (textObs .timedOut leanAcceptText "")
       (.status "timeout" "")]

def fvdepStubCases : List Checked :=
  [depSrc 3867 "leanchecker" "D3 exact lean accept" (exitObs 0
      "Lean default kernel accepts the solution\n" "") (.status "accept" ""),
   depSrc 3867 "con-leche" "D3 exact con accept" (exitObs 0
       "con-leche: accepted 3 declarations (--verified)\n" "") (.status "accept" ""),
   depSrc 3867 "nanoda" "D3 silent accept" (exitObs 0 "" "") (.status "accept" ""),
   depSrc 3870 "leanchecker" "D3 signal" (exitObs 137 "" "") (.status "crash" ""),
   depSrc 3871 "con-leche" "D3 reject" (exitObs 1 "" "con-leche: invalid: type mismatch t=0.0s\n")
       (.status "reject" ""),
   depSrc 3871 "nanoda" "D3 timeout" (textObs .timedOut "" "") (.status "timeout" ""),
   depSrc 3874 "leanchecker" "D3 extra output" (exitObs 0
       "Lean default kernel accepts the solution\nx\n" "") (.status "crash" ""),
   depSrc 3875 "con-leche" "D3 decline" (exitObs 2 ""
       "con-leche: not implemented yet: nested t=0.1s\n") (.status "decline"
       "con-leche: not implemented yet: nested"),
   depSrc 3876 "nanoda" "D3 extra stderr" (exitObs 0 "" "note\n") (.status "crash" "")]

def fvaBoundaryCases : List Checked :=
  [faEdge 71 "lean4lean" "exact limit" (exitObs 1 "uncaught exception: unknown constant" "")
      (.status "decline" ""),
   faEdge 71 "lean4lean" "short resource literal" (exitObs 1 "uncaught exception: unknown constan"
       "") (.status "reject" ""),
   faEdge 71 "lean4lean" "resource literal plus byte" (exitObs 1
       "uncaught exception: unknown constantx" "") (.status "decline" ""),
   faEdge 71 "lean4lean" "exception prefix missing space" (exitObs 1
       "uncaught exception:unknown constant" "") (.status "reject" ""),
   faEdge 71 "lean4lean" "prefix not at line start" (exitObs 1
       "prefix uncaught exception: unknown constant\n" "") (.status "reject" ""),
   faEdge 71 "lean4lean" "CRLF final exception" (exitObs 1
       "noise\r\nuncaught exception: deterministic timeout\r\n" "") (.status "decline" ""),
   faEdge 71 "lean4lean" "old limit new refutation" (exitObs 1
       "uncaught exception: deterministic timeout\nuncaught exception: declaration type mismatch\n"
       "") (.status "reject" ""),
   faEdge 71 "lean4lean" "old refutation new limit" (exitObs 1
       "uncaught exception: declaration type mismatch\nuncaught exception: unknown constant\n" "")
       (.status "decline" ""),
   faEdge 71 "lean4lean" "last exception not last line" (exitObs 1
       "uncaught exception: unknown constant\ntrailing diagnostic\n" "") (.status "decline" ""),
   faEdge 71 "lean4lean" "bare final prefix" (exitObs 1
       "uncaught exception: unknown constant\nuncaught exception: \n" "") (.status "reject" ""),
   faEdge 71 "lean4lean" "final marker wins" (exitObs 1
       "uncaught exception: at X: (kernel) deep recursion detected: (kernel) type mismatch\n" "")
       (.status "reject" ""),
   faEdge 71 "lean4lean" "marker trailing empty" (exitObs 1
       "uncaught exception: at X: (kernel) deep recursion detected: (kernel) \n" "") (.status
       "reject" ""),
   faEdge 71 "lean4lean" "only resource text" (exitObs 1 "unknown constant" "") (.status "reject"
       ""),
   faEdge 139 "con-leche" "no declineOn for con" (exitObs 1 "uncaught exception: unknown constant\n"
       "") (.status "reject" ""),
   faEdge 139 "lean4lean" "rc2 regardless of text" (exitObs 2
       "uncaught exception: declaration type mismatch\n" "") (.status "decline" ""),
   faEdge 139 "lean4lean" "rc0 regardless of text" (exitObs 0
       "uncaught exception: declaration type mismatch\n" "") (.status "accept" ""),
   faEdge 139 "lean4lean" "err unused" (exitObs 1 "" "uncaught exception: unknown constant")
       (.status "reject" ""),
   faEdge 139 "lean4lean" "incomplete out not consulted" (exitObs 1
       "uncaught exception: deep recursion detected" "" false false) (.status "decline" ""),
   faEdge 140 "lean4lean" "invalid UTF8 after limit text" ({ (exitObs 1
       "uncaught exception: unknown constant\n" "") with
       out := "uncaught exception: unknown constant\n".toUTF8.push 0xff }) .ioError,
   faEdge 140 "lean4lean" "invalid UTF8 on ignored stderr" ({ (exitObs 1
       "uncaught exception: unknown constant" "") with err := ⟨#[0xff]⟩ }) (.status "decline" ""),
   faEdge 140 "lean4lean" "invalid UTF8 at rc0 not read" ({ (exitObs 0 "" "") with out := ⟨#[0xc0,
       0x80]⟩ }) (.status "accept" ""),
   faEdge 140 "leanchecker" "invalid UTF8 no declineOn" ({ (exitObs 1 "" "") with out := ⟨#[0xff]⟩
       }) (.status "reject" ""),
   faEdge 53 "lean4lean" "deep limit minus last byte" (exitObs 1
       "uncaught exception: deep recursion detecte" "") (.status "reject" ""),
   faEdge 53 "lean4lean" "deep limit plus byte" (exitObs 1
       "uncaught exception: deep recursion detected!" "") (.status "decline" ""),
   faEdge 53 "lean4lean" "heartbeat limit minus last byte" (exitObs 1
       "uncaught exception: deterministic timeou" "") (.status "reject" ""),
   faEdge 53 "lean4lean" "heartbeat limit plus byte" (exitObs 1
       "uncaught exception: deterministic timeout!" "") (.status "decline" ""),
   faEdge 71 "lean4lean" "kernel marker missing trailing space" (exitObs 1
       "uncaught exception: at X: (kernel)deep recursion detected" "") (.status "reject" ""),
   faEdge 71 "lean4lean" "extra byte after kernel marker before resource" (exitObs 1
       "uncaught exception: at X: (kernel)  deep recursion detected" "") (.status "reject" "")]

def fvdepBoundaryCases : List Checked :=
  [depEdge 162 "leanchecker" "lean accept plus 1 byte" (exitObs 0
      "Lean default kernel accepts the solution\nx" "") (.status "crash" ""),
   depEdge 162 "leanchecker" "lean accept prepended byte" (exitObs 0
       "xLean default kernel accepts the solution\n" "") (.status "crash" ""),
   depEdge 162 "leanchecker" "lean CRLF" (exitObs 0 "Lean default kernel accepts the solution\r\n"
       "") (.status "crash" ""),
   depEdge 162 "leanchecker" "lean stderr incomplete only" (exitObs 0
       "Lean default kernel accepts the solution\n" "" true false) (.status "crash" ""),
   depEdge 162 "leanchecker" "lean stdout incomplete only" (exitObs 0
       "Lean default kernel accepts the solution\n" "" false true) (.status "crash" ""),
   depEdge 128 "con-leche" "con LF to CRLF" (exitObs 0
       "con-leche: accepted 1 declarations (--verified)\r\n" "") (.status "crash" ""),
   depEdge 128 "con-leche" "con leading zeros" (exitObs 0
       "con-leche: accepted 0000 declarations (--verified)\n" "") (.status "accept" ""),
   depEdge 128 "con-leche" "con embedded non-digit" (exitObs 0
       "con-leche: accepted 10a22 declarations (--verified)\n" "") (.status "crash" ""),
   depEdge 128 "con-leche" "con Unicode digit" (exitObs 0
       "con-leche: accepted ١ declarations (--verified)\n" "") (.status "crash" ""),
   depEdge 128 "con-leche" "con plus sign" (exitObs 0
       "con-leche: accepted +1 declarations (--verified)\n" "") (.status "crash" ""),
   depEdge 128 "con-leche" "con extra suffix byte" (exitObs 0
       "con-leche: accepted 1 declarations (--verified)\nx" "") (.status "crash" ""),
   depEdge 128 "con-leche" "con missing suffix byte" (exitObs 0
       "con-leche: accepted 1 declarations (--verified)" "") (.status "crash" ""),
   depEdge 128 "con-leche" "con extra prefix byte" (exitObs 0
       "xcon-leche: accepted 1 declarations (--verified)\n" "") (.status "crash" ""),
   depEdge 128 "con-leche" "con stderr incomplete only" (exitObs 0
       "con-leche: accepted 1 declarations (--verified)\n" "" true false) (.status "crash" ""),
   depEdge 162 "nanoda" "nanoda stderr incomplete only" (exitObs 0 "" "" true false) (.status
       "crash" ""),
   depEdge 162 "nanoda" "nanoda stdout incomplete only" (exitObs 0 "" "" false true) (.status
       "crash" ""),
   depEdge 171 "leanchecker" "lean reject exact" (exitObs 1
       "Lean default kernel rejects the solution: " "") (.status "reject" ""),
   depEdge 171 "leanchecker" "lean reject + one byte" (exitObs 1
       "Lean default kernel rejects the solution: x" "") (.status "reject" ""),
   depEdge 171 "leanchecker" "lean reject - one byte" (exitObs 1
       "Lean default kernel rejects the solution:" "") (.status "crash" ""),
   depEdge 171 "leanchecker" "lean reject after another line" (exitObs 1
       "noise\nLean default kernel rejects the solution: " "") (.status "crash" ""),
   depEdge 171 "leanchecker" "lean reject CRLF suffix" (exitObs 1
       "Lean default kernel rejects the solution: \r\n" "") (.status "reject" ""),
   depEdge 171 "leanchecker" "lean reject err only" (exitObs 1 ""
       "Lean default kernel rejects the solution: ") (.status "crash" ""),
   depEdge 171 "leanchecker" "quot exact" (exitObs 1
       "Lean default kernel accepts the solution\nQuotient post-check rejects the solution: " "")
       (.status "reject" ""),
   depEdge 171 "leanchecker" "quot minus last byte" (exitObs 1
       "Lean default kernel accepts the solution\nQuotient post-check rejects the solution:" "")
       (.status "crash" ""),
   depEdge 171 "leanchecker" "quot plus one byte" (exitObs 1
       "Lean default kernel accepts the solution\nQuotient post-check rejects the solution: x" "")
       (.status "reject" ""),
   depEdge 171 "leanchecker" "quot CRLF in accept line" (exitObs 1
       "Lean default kernel accepts the solution\r\nQuotient post-check rejects the solution: " "")
       (.status "crash" ""),
   depEdge 171 "con-leche" "con reject exact" (exitObs 1 "" "con-leche: invalid:") (.status "reject"
       ""),
   depEdge 171 "con-leche" "con reject - one byte" (exitObs 1 "" "con-leche: invalid") (.status
       "crash" ""),
   depEdge 171 "con-leche" "con reject + one byte" (exitObs 1 "" "con-leche: invalid:x") (.status
       "reject" ""),
   depEdge 171 "con-leche" "con reject stderr incomplete" (exitObs 1 "" "con-leche: invalid:" true
       false) (.status "reject" ""),
   depEdge 171 "nanoda" "nanoda reject exact" (exitObs 1 ""
       "Error: export file declares unpermitted axiom") (.status "reject" ""),
   depEdge 171 "nanoda" "nanoda reject - one byte" (exitObs 1 ""
       "Error: export file declares unpermitted axio") (.status "crash" ""),
   depEdge 171 "nanoda" "nanoda reject + one byte" (exitObs 1 ""
       "Error: export file declares unpermitted axiomx") (.status "reject" ""),
   depEdge 171 "nanoda" "nanoda reject stderr incomplete" (exitObs 1 ""
       "Error: export file declares unpermitted axiom" true false) (.status "reject" ""),
   depEdge 178 "con-leche" "decline exact prefix" (exitObs 2 "" "con-leche: not implemented yet:")
       (.status "decline" "con-leche: not implemented yet:"),
   depEdge 178 "con-leche" "decline - one byte" (exitObs 2 "" "con-leche: not implemented yet")
       (.status "crash" ""),
   depEdge 178 "con-leche" "decline + one byte" (exitObs 2 "" "con-leche: not implemented yet:x")
       (.status "decline" "con-leche: not implemented yet:x"),
   depEdge 178 "con-leche" "decline incomplete streams" (exitObs 2 "extra"
       "con-leche: not implemented yet: x" false false) (.status "decline"
       "con-leche: not implemented yet: x"),
   depEdge 151 "con-leche" "decline CRLF without time" (exitObs 2 ""
       "con-leche: not implemented yet: x\r\nnext") (.status "decline"
       "con-leche: not implemented yet: x\r"),
   depEdge 151 "con-leche" "decline CRLF with time" (exitObs 2 ""
       "con-leche: not implemented yet: x t=2\r\nnext") (.status "decline"
       "con-leche: not implemented yet: x"),
   depEdge 151 "con-leche" "last bare time marker" (exitObs 2 ""
       "con-leche: not implemented yet: x t=") (.status "decline"
       "con-leche: not implemented yet: x"),
   depEdge 151 "con-leche" "time token not marker" (exitObs 2 ""
       "con-leche: not implemented yet: xt=2") (.status "decline"
       "con-leche: not implemented yet: xt=2"),
   depEdge 151 "con-leche" "several markers incl empty tail" (exitObs 2 ""
       "con-leche: not implemented yet: x t=1 t=2 t=") (.status "decline"
       "con-leche: not implemented yet: x t=1 t=2"),
   depEdge 128 "con-leche" "long digit run" (exitObs 0 ("con-leche: accepted " ++ repeatChar 120
       '9' ++ " declarations (--verified)\n") "") (.status "accept" ""),
   depEdge 151 "con-leche" "invalid UTF8 same line uses bytewise fallback" ({ (exitObs 2 "" "") with
       err := ("con-leche: not implemented yet: π".toUTF8.push 0xff) }) (.status "decline"
       ("con-leche: not implemented yet: " ++ String.ofList [Char.ofNat 0xcf, Char.ofNat 0x80,
       Char.ofNat 0xff])),
   depEdge 171 "leanchecker" "reject prefix before invalid UTF8" ({ (exitObs 1 "" "") with
       out := "Lean default kernel rejects the solution: ".toUTF8.push 0xff }) (.status "reject"
       ""),
   depEdge 151 "con-leche" "exact 1024-byte detail" (exitObs 2 ""
       ("con-leche: not implemented yet: " ++ repeatChar 992 'x')) (.status "decline"
       ("con-leche: not implemented yet: " ++ repeatChar 992 'x')),
   depEdge 151 "con-leche" "1025-byte detail" (exitObs 2 "" ("con-leche: not implemented yet: " ++
       repeatChar 993 'x')) (.status "decline" ("con-leche: not implemented yet: " ++ repeatChar 989
       'x' ++ "...")),
   depEdge 151 "con-leche" "multibyte scalar crosses 1021-byte cut" (exitObs 2 ""
       ("con-leche: not implemented yet: " ++ repeatChar 988 'x' ++ "λabc")) (.status "decline"
       ("con-leche: not implemented yet: " ++ repeatChar 988 'x' ++ "...")),
   depEdge 151 "con-leche" "multibyte scalar fits 1021-byte cut exactly" (exitObs 2 ""
       ("con-leche: not implemented yet: " ++ repeatChar 987 'x' ++ "λabcd")) (.status "decline"
       ("con-leche: not implemented yet: " ++ repeatChar 987 'x' ++ "λ...")),
   depEdge 128 "con-leche" "con accept head missing space" (exitObs 0
       "con-leche: accepted1 declarations (--verified)\n" "") (.status "crash" ""),
   depEdge 128 "con-leche" "con accept head extra space in digit run" (exitObs 0
       "con-leche: accepted  1 declarations (--verified)\n" "") (.status "crash" "")]

def fvapiBoundaryCases : List Checked :=
  [apiEdge 17 "lean4lean" "crash literal exact" (exitObs 1 "" "deep recursion detected") (.status
      "crash" ""),
   apiEdge 17 "lean4lean" "crash literal plus 1 byte" (exitObs 1 "" "deep recursion detectedx")
       (.status "crash" ""),
   apiEdge 17 "lean4lean" "crash literal - 1 byte" (exitObs 1 "" "deep recursion detecte") (.status
       "reject" ""),
   apiEdge 17 "lean4lean" "crash literal in quoted location" (exitObs 1 ""
       "error: at «deep recursion detected»: type mismatch") (.status "crash" ""),
   apiEdge 17 "lean4lean" "crash literal split LF" (exitObs 1 "" "deep recursion\ndetected")
       (.status "reject" ""),
   apiEdge 17 "lean4lean" "crash literal followed CRLF" (exitObs 1 ""
       "noise\r\ndeep recursion detected\r\n") (.status "crash" ""),
   apiEdge 17 "lean4lean" "case-sensitive regex" (exitObs 1 "" "Deep recursion detected") (.status
       "reject" ""),
   apiEdge 17 "lean4lean" "crash literal on stdout only" (exitObs 1 "deep recursion detected" "")
       (.status "reject" ""),
   apiEdge 17 "lean4lean" "complete flags ignored" (exitObs 1 "" "deep recursion detected" false
       false) (.status "crash" ""),
   apiEdge 16 "lean4lean" "accept overrides crash pattern" (exitObs 0 "" "deep recursion detected")
       (.status "accept" ""),
   apiEdge 25 "lean4lean" "unmapped overrides pattern" (exitObs 2 "" "deep recursion detected")
       (.status "crash" ""),
   apiEdge 17 "con-leche" "other kernel no crash pattern" (exitObs 1 "" "deep recursion detected")
       (.status "reject" ""),
   apiEdge 20 "lean4lean" "inactive decline pattern exact" (exitObs 1 ""
       "unknown constant 'Nat.missing") (.status "reject" ""),
   apiEdge 20 "lean4lean" "inactive decline pattern near miss" (exitObs 1 "" "unknown constant ")
       (.status "reject" ""),
   apiEdge 20 "lean4lean" "inactive decline pattern rc2" (exitObs 2 "" "unknown constant Foo_2")
       (.status "crash" ""),
   apiEdge 17 "lean4lean" "other limit message" (exitObs 1 "" "deterministic timeout") (.status
       "reject" ""),
   apiEdge 17 "lean4lean" "invalid UTF8 makes entire stderr empty" ({ (exitObs 1 "" "") with
       err := "deep recursion detected\n".toUTF8.push 0xff }) (.status "reject" ""),
   apiEdge 17 "lean4lean" "invalid UTF8 stdout unused" ({ (exitObs 1 "" "deep recursion detected")
       with out := ⟨#[0xff]⟩ }) (.status "crash" "")]

private def allKernels : List String :=
  ["leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]

private def depKernels : List String := ["leanchecker", "con-leche", "nanoda"]

private def boundaryCodes : List Nat := [0, 1, 2, 3, 124, 128, 129, 134, 137, 153, 255]

-- Every listed code on every shipped kernel, empty streams; infrastructure/timeout precedence.
private def codeCases : List Checked :=
  [("fva", allKernels), ("fvdep", depKernels), ("fvapi", allKernels)].flatMap fun (t, ks) =>
    ks.flatMap fun k =>
      let check (label : String) := checked t k "empty streams + exit map" label
      let exited := boundaryCodes.map fun n =>
        let word := match t, n with
          | "fva", 0 => "accept"
          | "fva", 1 => "reject"
          | "fva", 2 => "decline"
          | "fva", 124 | "fva", 137 => "timeout"
          | "fvapi", 0 => "accept"
          | "fvapi", 1 => "reject"
          | "fvdep", 0 => if k == "nanoda" then "accept" else "crash"
          | _, _ => "crash"
        check s!"rc {n}" (exitObs n "" "") (.status word "")
      exited ++
        [check "timedOut" (textObs .timedOut "" "") (.status "timeout" ""),
         check "setup" (textObs (.setup "fixture") "" "") .infra,
         check "protocol" (textObs (.protocol "fixture") "" "") .infra]

-- Fixed fixtures with independent expected values; the generalized classifier sees only Vector.
def namedCases : List Checked :=
  fvaSourceCases ++ fvdepSourceCases ++ fvdepStubCases ++ fvaBoundaryCases ++ fvdepBoundaryCases ++
    fvapiBoundaryCases ++ codeCases

def named : List Vector := namedCases.map (·.vector)

-- Fixed-seed generator. Draw high bits of a 64-bit LCG, not the short-period low bits.
def draw (bound : Nat) : StateM Nat Nat := do
  let s ← get
  let s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  set s
  return (s / 4294967296) % bound

private def pick {α : Type} (xs : Array α) (fallback : α) : StateM Nat α := do
  return xs[(← draw xs.size)]?.getD fallback

private def randomBytes : StateM Nat ByteArray := do
  let n ← draw 24
  let mut b := ByteArray.empty
  for _ in [:n] do b := b.push (UInt8.ofNat (← draw 256))
  return b

private def mutateBytes (b : ByteArray) (fragments : Array ByteArray) : StateM Nat ByteArray := do
  match ← draw 9 with
  | 0 | 1 => return b
  | 2 => return b ++ (← randomBytes)
  | 3 => return (← randomBytes) ++ b
  | 4 => return b.extract 0 (← draw (b.size + 1))
  | 5 => return b.extract (← draw (b.size + 1)) b.size
  | 6 => return b ++ (← pick fragments .empty)
  | 7 => return (← pick fragments .empty) ++ b
  | _ => return ← randomBytes

private def fvaSamples : Array (Nat × String × String) :=
  #[(0, "", ""),
    (1, "type mismatch\n", ""),
    (1, "uncaught exception: at X: (kernel) deep recursion detected\n", ""),
    (1, "uncaught exception: at X: (kernel) deterministic timeout\n", ""),
    (1, "uncaught exception: unknown constant Foo\n", ""),
    (1, "uncaught exception: unknown constant\nuncaught exception: mismatch\n", ""),
    (2, "", ""),
    (124, "", ""),
    (137, "", ""),
    (1, ("uncaught exception: at «x: (kernel) unknown constant»: (kernel) declaration type " ++
        "mismatch\n"), "")]

private def depLeanSamples : Array (Nat × String × String) :=
  #[(0, "Lean default kernel accepts the solution\n", ""),
    (1, ("Lean default kernel rejects the solution: while replaying declaration " ++
        ("'KernelProbe.forged':\n(kernel) declaration type mismatch, 'KernelProbe.forged' has " ++
            "type\n  True\nbut it is expected to have type\n  False\n")), ""),
    (1, "Lean default kernel accepts the solution\nQuotient post-check rejects the solution: x\n",
        ""),
    (1, "Lean default kernel rejects the solution: ", ""),
    (1, "", "uncaught exception: bad export\n"),
    (0, "", "")]

private def depConSamples : Array (Nat × String × String) :=
  #[(0, "con-leche: accepted 7 declarations (--verified)\n", ""),
    (0, "con-leche: accepted 0 declarations (--verified)\n", ""),
    (0, "con-leche: accepted 00012 declarations (--verified)\n", ""),
    (1, "", "con-leche: invalid: x t=0.3s\n"),
    (2, "", "con-leche: not implemented yet: feature t=0.2s\n"),
    (2, "", "con-leche: not implemented yet: λ t=1 t=2\n"),
    (0, "con-leche: accepted  declarations (--verified)\n", ""),
    (0, "con-leche: accepted 12a declarations (--verified)\n", ""),
    (3, "", "con-leche: not implemented yet: x\n")]

private def depNanoSamples : Array (Nat × String × String) :=
  #[(0, "", ""),
    (1, "", "Error: export file declares unpermitted axiom \"x\"\n"),
    (1, "", "Error: something else\n"),
    (0, "noise", ""),
    (2, "", "")]

private def apiSamples : Array (Nat × String × String) :=
  #[(0, "", ""),
    (0, "", "deep recursion detected"),
    (1, "", "type mismatch\n"),
    (1, "", "uncaught exception: deep recursion detected\n"),
    (1, "", "noise\nunknown constant Foo_2\n"),
    (1, "", "unknown constant 'Nat.missing"),
    (1, "", "deterministic timeout"),
    (2, "", ""),
    (124, "", ""),
    (137, "", ""),
    (1, "deep recursion detected", "")]

private def fragmentsFor : String → Array ByteArray
  | "fva" => #["uncaught exception: ", ": (kernel) ", "deep recursion detected",
      "deterministic timeout", "unknown constant", "declaration type mismatch", "\n", "\r\n",
      "at «x: (kernel) unknown constant»: (kernel) ", "λ", ""].map String.toUTF8
  | "fvdep" => #["Lean default kernel accepts the solution\n",
      "Lean default kernel rejects the solution: ", "Quotient post-check rejects the solution: ",
      "con-leche: accepted ", " declarations (--verified)\n", "con-leche: invalid:",
      "con-leche: not implemented yet:", "Error: export file declares unpermitted axiom", " t=",
      "0", "999", "a", "\n", "\r\n", "λ", ""].map String.toUTF8
  | "fvapi" => #["deep recursion detected", "unknown constant ", "Nat.missing", "'", "Foo_2",
      "UNSUPPORTED:", "deterministic timeout", "\r\n", "\n", "λ", ""].map String.toUTF8
  | _ => #[]

private def samplesFor (tool kernel : String) : Array (Nat × String × String) :=
  if tool == "fva" then fvaSamples
  else if tool == "fvapi" then apiSamples
  else if kernel == "leanchecker" then depLeanSamples
  else if kernel == "con-leche" then depConSamples
  else depNanoSamples

private def generatedOne (tool : String) (seed i : Nat) : StateM Nat Vector := do
  let ks := (if tool == "fvdep" then depKernels else allKernels).toArray
  let k ← pick ks "leanchecker"
  let (sampleCode, out, err) ← pick (samplesFor tool k) (0, "", "")
  let code ← if (← draw 4) == 0 then
      if (← draw 2) == 0 then draw 256 else pick boundaryCodes.toArray 0
    else pure sampleCode
  let ending : End ← match ← draw 18 with
    | 0 => pure .timedOut
    | 1 => pure (.setup "generated setup")
    | 2 => pure (.protocol "generated protocol")
    | _ => pure (.exited code)
  let fs := fragmentsFor tool
  let (out, err) ← if (← draw 3) == 0 then pure (out.toUTF8, err.toUTF8)
    else do pure (← mutateBytes out.toUTF8 fs, ← mutateBytes err.toUTF8 fs)
  let outComplete := (← draw 5) != 0
  let errComplete := (← draw 5) != 0
  let out ← if outComplete then pure out else pure (out.extract 0 (← draw (out.size + 1)))
  let err ← if errComplete then pure err else pure (err.extract 0 (← draw (err.size + 1)))
  return ⟨tool, k, s!"generated seed={seed} i={i}", ⟨ending, out, err, outComplete, errComplete⟩⟩

/-- n observations per tool, 3*n in all, stable for seed. -/
def generated (seed n : Nat) : List Vector :=
  ((do
    let mut vs := #[]
    for tool in ["fva", "fvdep", "fvapi"] do
      for i in [:n] do vs := vs.push (← generatedOne tool seed i)
    return vs.toList : StateM Nat (List Vector)).run seed).1

end FvaRecheckTest.Oracle
