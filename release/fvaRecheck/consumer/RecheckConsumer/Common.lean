import FvaRecheck

/-!
# A consumer of the released `fvaRecheck` (contract `docs/contracts/U38-recheck.md` C14 A3, v2.4)

fvdep's and fvapi's kernel re-checks as package data, each tool's settings at its pin: the package
(required by git at its release tag) launches, sandboxes, classifies and judges.
-/

namespace RecheckConsumer

open FvaRecheck

/-- One tool's kernel re-check. -/
structure Tool where
  name : String
  /-- The tool's pinned revision (its first 12 hex digits). -/
  pin : String
  profile : Profile
  /-- The tool's run order. -/
  selected : List String
  policy : Policy

def bytes (s : String) : List UInt8 := s.toUTF8.toList

def KiB : Nat := 1024
def MiB : Nat := 1024 * KiB
def GiB : Nat := 1024 * MiB

/-- The standard axioms, as both tools permit them. -/
def axiomsJson : String := "[\"propext\",\"Classical.choice\",\"Quot.sound\"]"

/-- leanchecker's kernel code lives in the toolchain's shared libraries: their sha256 in the
official Lean 4.35.0 x86_64 release (fva's `trust/kernel-pins.tsv`; neither tool pins a library by
itself: fvdep pins a toolchain fingerprint, fvapi a digest of the whole prefix). -/
def leancheckerLibs : List (Loc × String) :=
  [(.sysroot "lib/lean/libLake_shared.so",
     "d68867df340056b40726fde3939a9d2021901cc6944f971dd6a6a778bd9ea25b"),
   (.sysroot "lib/lean/libInit_shared.so",
     "7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350"),
   (.sysroot "lib/lean/libleanshared_2.so",
     "141cbfdb3bc2016cd68e0bebc2e5494818213b462ed985afa6d975d4872fb8ec"),
   (.sysroot "lib/lean/libleanshared_1.so",
     "691bf49d9e542a15808fad9d1f8c5df45860166f77efa57961b5335e65a3a0ed"),
   (.sysroot "lib/lean/libleanshared.so",
     "efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4")]

end RecheckConsumer
