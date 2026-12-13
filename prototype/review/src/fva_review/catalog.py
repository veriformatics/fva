"""Pattern catalog (D26 prototype): claims that are instances of a reviewed-once pattern.

A pattern = a statement template, matched structurally on the parsed statement (binder names,
the artifact's module + the export name are holes). A match shows the pattern's fixed sentence in
place of a bespoke review. No model. A pattern's template + sentence are reviewed once, like FVA's
specs. PROTOTYPE shortcut: IMPLEMENT matches the elaborated Expr (catalog constants in the spec,
origin by .olean file, never by name); here the printed text is parsed back.
"""
from .term import T, parse, ParseError

PATTERNS = [
    {"id": "clamp-s32",
     "template": '∀ (x lo hi : BitVec 32), FVA.Wasm.Exec.Returns M "f" [FVA.Wasm.Exec.Val.i32 x, '
                 'FVA.Wasm.Exec.Val.i32 lo, FVA.Wasm.Exec.Val.i32 hi] [FVA.Wasm.Exec.Val.i32 '
                 '(if x.slt lo = true then lo else if hi.slt x = true then hi else x)]',
     "sentence": "{f}(x, lo, hi) always returns: lo when x < lo, else hi when x > hi, else x, "
                 "comparing as signed 32-bit integers (lo is tested first, so lo > hi gives lo or hi)."},
    {"id": "gcd-u32",
     "template": '∀ (a b : BitVec 32), FVA.Wasm.Exec.Returns M "f" [FVA.Wasm.Exec.Val.i32 a, '
                 'FVA.Wasm.Exec.Val.i32 b] [FVA.Wasm.Exec.Val.i32 (BitVec.ofNat 32 (a.toNat.gcd b.toNat))]',
     "sentence": "{f}(a, b) always returns the greatest common divisor of a and b read as unsigned "
                 "32-bit integers (gcd(a, 0) = a, gcd(0, 0) = 0)."},
    {"id": "sum-below-u32",
     "template": '∀ (n : BitVec 32), FVA.Wasm.Exec.Returns M "f" [FVA.Wasm.Exec.Val.i32 n] '
                 '[FVA.Wasm.Exec.Val.i32 (BitVec.ofNat 32 (List.range n.toNat).sum)]',
     "sentence": "{f}(n) always returns 0 + 1 + … + (n − 1) for n read as unsigned, wrapped to 32 bits."},
]


def canon(t: T, env: dict, holes: dict):
    """Structure with binders numbered, the module + export name as holes."""
    k = t.kind
    if k == "forall":
        env = dict(env)
        bs = []
        for i, (n, ty) in enumerate(t.val):
            env[n] = f"#{len(env)}"
            bs.append(canon(ty, env, holes))
        return ("forall", tuple(bs), canon(t.args[0], env, holes))
    if k == "var":
        return ("var", env.get(t.val, t.val))
    if k == "const" and (t.val.endswith(".Lifted.module") or t.val == "M"):
        holes.setdefault("module", t.val)
        return ("hole", "module")
    if k == "str":
        holes.setdefault("export", t.val)
        return ("hole", "export")
    if k == "match":
        f = tuple((canon(p, env, holes), canon(b, env, holes)) for p, b in t.val)
    else:
        f = t.val if isinstance(t.val, str) or t.val is None else canon(t.val, env, holes)
    return (k, f, tuple(canon(a, env, holes) for a in t.args))


COMPILED = [(p, canon(parse(p["template"]), {}, {})) for p in PATTERNS]


def match(statement: str) -> dict | None:
    try:
        holes = {}
        c = canon(parse(statement), {}, holes)
    except ParseError:
        return None
    for p, pc in COMPILED:
        if c == pc:
            return {"pattern": p["id"], "sentence": p["sentence"].format(f=holes.get("export", "f")),
                    "module": holes.get("module")}
    return None
