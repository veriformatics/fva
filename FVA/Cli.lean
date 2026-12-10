import FVA.Version

/-! Command dispatch, kept pure so tests can drive it without spawning a process. -/

namespace FVA.Cli

/-- Result of one CLI invocation: text for stdout or stderr, and the exit code. -/
structure Outcome where
  /-- Text for standard output. -/
  out : String := ""
  /-- Text for standard error. -/
  err : String := ""
  /-- Process exit code. -/
  code : UInt32 := 0
deriving Repr, BEq

/-- Top-level help text. -/
def helpText : String :=
  "Usage: fva <command> [options]\n\n" ++
  "FVA checks formal proofs about compiled WebAssembly programs.\n\n" ++
  "Commands:\n" ++
  "  help      Show this help.\n" ++
  "  init      Create a verification project with FVA in it.\n" ++
  "  version   Show the FVA version.\n" ++
  "  decode    Show a summary of each .wasm file that FVA decodes.\n" ++
  "  lift      Write a Lean module that holds a .wasm file and its decoded syntax.\n" ++
  "  difftest  Compare the Lean semantics with wasmtime on the exported functions of .wasm\n" ++
  "            files.\n" ++
  "  trust     Check that a project's claims are proven, about the artifact, with a small\n" ++
  "            spec.\n" ++
  "  explain   Explain a project's claims in plain English and compare them with your\n" ++
  "            requirements.\n" ++
  "  blob      Write a Lean module that holds the bytes of a file.\n" ++
  "  certify   Write a certificate: a claim that an output file stands in a relation to an\n" ++
  "            input file, and its proof by a verified checker.\n" ++
  "  call      Write the claim and the proof of what one call of an exported function\n" ++
  "            returns.\n" ++
  "  run       Run a WASI command on FVA's verified machine.\n" ++
  "  checkpoint\n" ++
  "            Write Lean modules that prove what one run of a WASI command does.\n\n" ++
  "Run \"fva <command> --help\" to see the arguments and options of a command.\n"

/-- Usage text of each command that takes arguments (`fva <command> --help`); `difftest`
prints its own. -/
def usage : String → Option String
  | "decode" => some <|
    "Usage: fva decode <file.wasm>...\n\n" ++
    "Show a summary of each .wasm file that FVA decodes.\n"
  | "lift" => some <|
    "Usage: fva lift <file.wasm> <out.lean> --ns <Namespace>\n\n" ++
    "Write a Lean module that holds the bytes of the .wasm file, its decoded syntax and the\n" ++
    "proof that the decoder gives this syntax. Run the command in the project root, and give\n" ++
    "the .wasm path relative to the project root, without `..`.\n"
  | "blob" => some <|
    "Usage: fva blob <file> <out.lean> --ns <Namespace>\n\n" ++
    "Write a Lean module that holds the bytes of the file. Run the command in the project\n" ++
    "root, and give the path relative to the project root, without `..`.\n"
  | "trust" => some <|
    "Usage: fva trust <project> --spec-module <M> [options]\n\n" ++
    "Build the project, then check that each claim of the spec module is proven, about the\n" ++
    "artifact, with a small spec. The report shows what you must read.\n\n" ++
    "Options:\n" ++
    "  --spec-module M       The module that states the claims (required).\n" ++
    "  --root-module R       The module that imports the proofs (default: the spec module's\n" ++
    "                        parent, for example Demo for Demo.Spec).\n" ++
    "  --subject M           Count the Lean module M as a subject. You can give this option\n" ++
    "                        more than once.\n" ++
    "  --paranoid            Replay the proofs with every bundled kernel.\n" ++
    "  --no-sandbox          Run the project's code and the proof kernels without the bwrap\n" ++
    "                        sandbox. Use this only inside a container that you trust.\n" ++
    "  --surface-budget N    Fail when the review surface has more than N code lines.\n" ++
    "  --json                Write the report as JSON.\n" ++
    "  --kernel-limit S      Stop a kernel replay after S seconds (S > 0, default 1200).\n" ++
    "  --canary-limit S      Stop a canary check after S seconds (S > 0, default 60).\n\n" ++
    "Exit status: 0 when the verdict is PASS, 1 when it is FAIL, 2 for a usage or setup\n" ++
    "error.\n"
  | "trust-matrix" => some <|
    "Usage: fva trust-matrix [--canary-limit S]\n\n" ++
    "Run every bundled proof kernel on every pinned canary: the known-false exports and the\n" ++
    "positive controls in trust/canaries/set.tsv. Each check runs in the bwrap sandbox. The\n" ++
    "output has one tab-separated row for each kernel and canary: kernel, canary, kind,\n" ++
    "status and milliseconds (\"-\" for a status from the cache). Run this command after a\n" ++
    "change of the toolchain or the canary pins, then compare the rows with\n" ++
    "trust/canaries/matrix.tsv.\n\n" ++
    "Options:\n" ++
    "  --canary-limit S   Stop each check after S seconds (S > 0, default 60).\n\n" ++
    "Exit status: 0 when every check ran, 1 when a canary file is missing or changed, 2 for a\n" ++
    "usage error, an empty canary set or a check that could not run.\n"
  | "explain" => some <|
    "Usage: fva explain <project> --spec-module <M> [options]\n\n" ++
    "Explain each claim in plain English, then compare the claims with your requirements.\n" ++
    "The requirements file has one \"## <id>\" line before each requirement. Without a\n" ++
    "requirements file, each claim is compared with its author's docstring. The model\n" ++
    "explains the claims without their names. The text is saved beside the spec module and\n" ++
    "shown again without a model call. A signed-in codex CLI writes the text.\n\n" ++
    "Options:\n" ++
    "  --spec-module M    The module that states the claims (required).\n" ++
    "  --root-module R    The module that imports the proofs.\n" ++
    "  --requirements F   Use the requirements file F (default: requirements.md beside the\n" ++
    "                     spec module, when it exists).\n" ++
    "  --model M          Use the model M.\n" ++
    "  --effort E         Use the reasoning effort E (default medium).\n" ++
    "  --force            Write the text again.\n" ++
    "  --json             Write the result as JSON.\n\n" ++
    "Exit status: 0 when the trust verdict is PASS, each requirement (or else each claim's\n" ++
    "docstring) matches and the saved text is current, 1 otherwise, 2 for a usage error.\n"
  | "certify" => some <|
    "Usage: fva certify <project> --relation R --input I --output O --ns Ns [options]\n\n" ++
    "Write a certificate: a claim that the output file stands in the relation R to the input\n" ++
    "file, and its proof by the verified checker of R. Then run lake build and fva trust.\n" ++
    "Give the files relative to the project, without `..`.\n\n" ++
    "Options:\n" ++
    "  --relation-module M   The module that defines R (needed for a relation outside FVA).\n" ++
    "  --sound-module P      The module that proves R's checker sound (same condition).\n\n" ++
    "Exit status: 0 when the files are written, 2 for a usage error or a missing file.\n"
  | "call" => some <|
    "Usage: fva call <Lifted.lean> <export> [<type>:<value>]... --spec <file.lean>\n" ++
    "       --proof <file.lean> [options]\n\n" ++
    "Call the exported function on the arguments with FVA's reference interpreter, then\n" ++
    "write a spec module with the claim of what the call returns and a proof module that\n" ++
    "proves it in the kernel. Then run lake build and fva trust. Give the paths relative to\n" ++
    "the project root, without `..`. An argument is i32:<n> or i64:<n> (decimal or 0x hex;\n" ++
    "a minus sign wraps), or f32:0x<bits> or f64:0x<bits>. The module must have no imports,\n" ++
    "globals, element or data segments and no start function. To keep the claim in a spec\n" ++
    "module that has other claims, move the claim there.\n\n" ++
    "Options:\n" ++
    "  --name N         The claim's name (default <export>_call).\n" ++
    "  --ns Ns          The namespace of the claim and its proof (default: the lifted\n" ++
    "                   module's namespace without its last part).\n" ++
    "  --max-steps K    Stop the call after K steps (default 1000000).\n" ++
    "  --force          Replace the spec and proof files when they exist.\n\n" ++
    "Exit status: 0 when the files are written, 1 when the call traps or does not finish,\n" ++
    "2 for a usage error or an unsupported module.\n"
  | "run" => some <|
    "Usage: fva run <file.wasm> [options] [-- <arguments>...]\n\n" ++
    "Run a WASI command on FVA's verified machine and its verified WASI host. The program\n" ++
    "gets the arguments after --, with the file name of the module as argument 0. FVA reads\n" ++
    "standard input and every --dir directory before the program starts, and writes the\n" ++
    "changed files back when the program stops. The clocks read 0. FVA supports the 20 WASI\n" ++
    "calls of its model. The module must export _start (no parameters, no results) and its\n" ++
    "memory, and must have no start function and no _initialize export.\n\n" ++
    "Options:\n" ++
    "  --dir HOST[::GUEST]   Give the program the directory HOST, under the name GUEST\n" ++
    "                        (default: HOST as written). You can give this option more\n" ++
    "                        than once. The directories must not overlap. FVA accepts\n" ++
    "                        regular files and directories only.\n" ++
    "  --env NAME=VALUE      Add an environment variable. You can give this option more\n" ++
    "                        than once; FVA keeps the order and duplicate names.\n" ++
    "  --random HEX          Give these bytes to every random_get call (cut or padded with\n" ++
    "                        zeros), in place of fresh random bytes.\n" ++
    "  --fuel N              Stop after N machine steps.\n\n" ++
    "Exit status: the program's exit status (statuses from 126 on are reported as 1), 0\n" ++
    "when _start returns, 134 when the program traps, 1 for an exception that no handler\n" ++
    "catches, 2 when FVA cannot run or finish the program (the message names the cause).\n"
  | "checkpoint" => some <|
    "Usage: fva checkpoint <file.wasm> <dir> --ns <Name> --lifted <Module> [options]\n" ++
    "       [-- <arguments>...]\n\n" ++
    "Run a WASI command as fva run does, and write Lean modules that prove what this run\n" ++
    "does. A claim about the command uses them in its proof. The modules go in <dir>, and\n" ++
    "the path of <dir> from the project root gives their module names. The file\n" ++
    "checkpoints.tsv in <dir> records the run and the sha256 of each module. The kernel\n" ++
    "checks every equation in the modules, so lake build fails when a module is wrong. The\n" ++
    "program gets the arguments after --, with the file name of the module as argument 0.\n" ++
    "The clocks read 0. Standard input is empty unless you give --stdin.\n\n" ++
    "Options:\n" ++
    "  --ns NAME             Put the generated declarations in namespace NAME.\n" ++
    "  --lifted MODULE       The module that fva lift wrote for this .wasm file.\n" ++
    "  --lifted-ns NAME      The namespace of that module (default: MODULE).\n" ++
    "  --dir HOST[::GUEST]   Give the program a directory, as for fva run.\n" ++
    "  --env NAME=VALUE      Add an environment variable, as for fva run.\n" ++
    "  --stdin FILE          Give the program the bytes of FILE as standard input.\n" ++
    "  --leaf N              Cut the run every N machine steps (default 1000), and before\n" ++
    "                        and after each WASI call.\n" ++
    "  --batch N             Put N segments in each module (default 10).\n" ++
    "  --fuel N              Stop with an error after N machine steps (default\n" ++
    "                        1000000000).\n" ++
    "  --check               Write nothing: run again and compare with <dir>/checkpoints.tsv.\n" ++
    "  --window K N          Write only segments K to K+N-1 as one self-contained module\n" ++
    "                        (Window.lean, its first state printed in full), with a digest\n" ++
    "                        of the state at each cut.\n" ++
    "  --census FILE         Also write each segment's run features to FILE (memory size,\n" ++
    "                        call depth, highest address, bulk bytes, WASI calls).\n" ++
    "  --random HEX          Give these bytes to every random_get call. For measurement runs:\n" ++
    "                        a claim must cover every random value, which FVA does not prove\n" ++
    "                        yet.\n\n" ++
    "The modules prove NAME.inst_eq (the module instantiates), NAME.launches (the command\n" ++
    "launches at _start), NAME.run_eq (the run from the world NAME.start stops in the state\n" ++
    "NAME.final) and NAME.valid (the module is valid). Prove a claim with launch_sysMust and\n" ++
    "these theorems; facts about NAME.final follow by decide +kernel.\n\n" ++
    "Exit status: 0 when the modules are written (with --check: when they match), 1 when\n" ++
    "--check finds a difference, 2 for a usage error or a run that FVA cannot finish (the\n" ++
    "message names the cause).\n"
  | "init" => some <|
    "Usage: fva init <directory> [--lib Name] [--wasm file.wasm]\n\n" ++
    "Create a verification project: FVA vendored in fva/, a lakefile, and templates for the\n" ++
    "spec and the proofs. With --wasm, also the artifact and its lifted module.\n\n" ++
    "Options:\n" ++
    "  --lib Name         The library name, a Lean module name (default Verified).\n" ++
    "  --wasm file.wasm   Copy this artifact into the project and lift it.\n\n" ++
    "Exit status: 0 when the project is written, 2 for a usage or setup error.\n"
  | _ => none

/-- Map command-line arguments to an outcome. -/
def dispatch : List String → Outcome
  | [] | ["help"] | ["--help"] | ["-h"] => { out := helpText }
  | ["version"] | ["--version"] => { out := s!"fva {FVA.version}\n" }
  | ["help", cmd] | [cmd, "--help"] | [cmd, "-h"] => match usage cmd with
    | some u => { out := u }
    | none => if bare.contains cmd then { out := helpText } else unknown cmd
  | cmd :: _ => match usage cmd with
    | some u => { err := s!"fva {cmd}: wrong arguments.\n\n{u}", code := 2 }
    | none => if bare.contains cmd then { err := helpText, code := 2 } else unknown cmd
where
  /-- Commands without arguments. -/
  bare : List String := ["help", "version"]
  /-- An unknown command: name it and point at the command list. -/
  unknown (cmd : String) : Outcome :=
    { err := s!"fva: unknown command \"{cmd}\". Run \"fva help\" to see the commands.\n"
      code := 2 }

end FVA.Cli
