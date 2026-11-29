import FVATest.Subjects.Bustools.Lifted
import FVATest.Subjects.Bustools.In.MatrixEc
import FVATest.Subjects.Bustools.In.Tc0004
import FVATest.Subjects.Bustools.In.ExpCount
import FVATest.Subjects.Bustools.In.Transcripts
import FVATest.Subjects.Bustools.In.T2g
import FVATest.Subjects.Bustools.Out
import FVA.Spec.Wasi.World

/-!
# bustools count-only build: its imports and the fromtext process (U29c, U29f)

`bustools-count.wasm` = `build`'s output (bustools `d4d7a283` + `stubs.cpp`, wasi-sdk 34.0,
sha256-pinned; fetched, never committed). Its code section exceeds `fva lift`'s threshold, so
`Lifted.decode_eq` is assembled from chunks; `fva trust` replays it with these claims.

The input files are bustools `d4d7a283`'s `test/test_cases/` files (`fixtures` pins each sha256),
each the blob module `In.<Name>`; `fva trust` checks every blob module against its file. `Out` =
the 1,582 bytes the pinned wasmtime 50.0.0 writes to stdout for the same command on the same files
(`preflight` pins their sha256). They are bustools' BUS format: a 46-byte header (`BUS` + a zero
byte, the 32-bit little-endian version 1, barcode length 16, UMI length 10, text length 26, the
text `converted from text format`), then one 32-byte record per line of `tc0004.txt`, in order: a
64-bit barcode and a 64-bit UMI (2 bits per base, A C G T = 0 1 2 3, the first base most
significant), a 32-bit equivalence class and count, flags 0, padding 0.
-/

namespace Subjects.Bustools

open FVA.Wasm FVA.Wasm.Exec FVA.Wasi

/-- The build imports exactly these WASI preview1 functions, in this order. -/
@[fva_claim] def wasiImports : Prop :=
  Lifted.module.imports.map (fun i => (i.module, i.name)) =
    ["args_get", "args_sizes_get", "environ_get", "environ_sizes_get", "clock_time_get",
      "fd_close", "fd_fdstat_get", "fd_fdstat_set_flags", "fd_prestat_get",
      "fd_prestat_dir_name", "fd_read", "fd_seek", "fd_write", "path_create_directory",
      "path_filestat_get", "path_open", "path_remove_directory", "path_unlink_file",
      "proc_exit", "random_get"].map (("wasi_snapshot_preview1", ·))

/-- ASCII text as bytes. -/
def ascii (s : String) : Bytes := s.toList.map fun c => c.toNat.toUInt8

/-- The process start (tc0004's fromtext step): the arguments `bustools-count.wasm fromtext -p
./test/test_cases/tc0004.txt`, no environment, empty stdin, the preopened directory `.` holding
`test/test_cases/` with the five tc0004 files and an empty `tmp/`, every clock at 0. -/
def start : State :=
  State.init [ascii "bustools-count.wasm", ascii "fromtext", ascii "-p",
      ascii "./test/test_cases/tc0004.txt"] [] []
    [(ascii ".", .dir [(ascii "test", .dir [(ascii "test_cases", .dir [
        (ascii "matrix.ec", .file In.MatrixEc.blob.data),
        (ascii "tc0004.txt", .file In.Tc0004.blob.data),
        (ascii "tc0004ExpResultsCount.txt", .file In.ExpCount.blob.data),
        (ascii "transcripts.txt", .file In.Transcripts.blob.data),
        (ascii "transcripts_to_genes.txt", .file In.T2g.blob.data)])]),
      (ascii "tmp", .dir [])])] [0, 0, 0, 0]

/-- The command launches at `_start`. From `start`, every launch finishes with `_start`
returning no value (exit status 0: the WASI command convention), its stdout exactly `Out`. -/
@[fva_claim] def fromtext : Prop :=
  (∃ c mem, Launch Lifted.module "_start" [] c mem) ∧
    ∀ c mem, Launch Lifted.module "_start" [] c mem →
      SysMust ((world Lifted.module mem).restrict (E Lifted.module mem)) true
        (fun o => ∃ τ s, o = .returned τ s [] ∧ τ.stdout = Out.blob.data) (start, c)

end Subjects.Bustools
