//! Places the pinned FVA release once, then becomes its `fva` (PREVIEW; std only, so the crate has no
//! dependency to audit: curl, sha256sum + tar do the work).
use std::env;
use std::error::Error;
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{exit, id, Command, Stdio};

const URL: &str = "https://github.com/veriformatics/fva/releases/download/preview-v0.1.0a1/fva-0.1.0a1-x86_64-linux.tar.gz";
const SHA256: &str = "e9a01b4866608800f2ba3e81ce0a1b6434c2f54f4b7c4504d177ddfc992820ff";

type Res<T> = Result<T, Box<dyn Error>>;

fn run(cmd: &mut Command) -> Res<String> {
    let name = cmd.get_program().to_string_lossy().into_owned();
    let out = cmd.stderr(Stdio::inherit()).output().map_err(|e| format!("cannot start {name}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{name} failed ({})", out.status).into());
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn home() -> Res<PathBuf> {
    if let Some(d) = env::var_os("FVA_HOME") {
        return Ok(d.into());
    }
    if let Some(d) = env::var_os("XDG_DATA_HOME").filter(|d| !d.is_empty()) {
        return Ok(Path::new(&d).join("fva"));
    }
    Ok(Path::new(&env::var_os("HOME").ok_or("HOME is not set")?).join(".local/share/fva"))
}

/// The unpacked release: a sibling directory renamed into place, so a parallel or interrupted first
/// run never leaves half of one.
fn root() -> Res<PathBuf> {
    let base = home()?;
    let dst = base.join(format!("release-{}", &SHA256[..12]));
    if dst.exists() {
        return Ok(dst);
    }
    let tmp = base.join(format!(".unpack-{}", id()));
    fs::create_dir_all(&tmp)?;
    let placed = (|| {
        let file = tmp.join("fva.tar.gz");
        eprintln!("fva: downloading {URL}");
        run(Command::new("curl").args(["-fsSL", "-o"]).arg(&file).arg(URL))?;
        let sum = run(Command::new("sha256sum").arg(&file))?;
        if sum.split_whitespace().next() != Some(SHA256) {
            return Err("the download does not have the pinned SHA-256 digest".into());
        }
        run(Command::new("tar").arg("-xzf").arg(&file).arg("-C").arg(&tmp))?;
        match fs::rename(tmp.join("fva"), &dst) {
            Err(e) if !dst.exists() => Err(e.into()),
            _ => Ok(()),
        }
    })();
    let _ = fs::remove_dir_all(&tmp);
    placed.map(|()| dst)
}

fn start() -> Res<()> {
    let root = root()?;
    let args: Vec<_> = env::args_os().skip(1).collect();
    let help = args.iter().any(|a| a == "--help" || a == "-h");
    if args.first().is_some_and(|a| a == "trust" || a == "explain") && !help {
        // the known-false proofs that test each kernel (sha256-pinned, fetched once)
        eprint!("{}", run(Command::new("bash").arg(root.join("scripts/fetch-canaries")))?);
    }
    let mut path = env::var_os("PATH").unwrap_or_default();
    path.push(":");
    path.push(root.join(".tools/bin"));
    let bin = root.join(".lake/build/bin/fva");
    Err(Command::new(bin).args(args).env("PATH", path).exec().into())
}

fn main() {
    if let Err(e) = start() {
        eprintln!("fva: {e}");
        exit(2);
    }
}
