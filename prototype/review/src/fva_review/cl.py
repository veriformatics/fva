"""Controlled-language rendering of a claim statement (D24 prototype).

Deterministic: a fixed sentence per construct, no model. A construct outside the grammar makes the
whole claim `unsupported` with the reason — never a partial or guessed sentence. The grammar's
words are defined once (GLOSSARY), reviewed once like FVA's specs.
"""
from .term import T, ParseError, parse

GLOSSARY = {
    "returns": "`f(args) returns v`: in every fresh instance of the artifact, under every host "
               "behavior, the call ends normally with exactly v: no trap, no uncaught exception, "
               "no endless run.",
    "after writing": "`after writing B at p, f(args) returns v`: the same, when the caller first "
                     "wrote the bytes B at address p of the instance's memory.",
    "32-bit": "a 32-bit value: arithmetic on it wraps around modulo 2^32.",
    "signed/unsigned": "a comparison or reading of a 32-bit value as a signed (two's complement) "
                       "or unsigned number.",
}


class Unsupported(Exception):
    pass


ARITH = {"+": "+", "-": "−", "*": "×", "/": "÷", "%": "mod", "^^^": "xor", "<<<": "shifted left by"}
REL = {"≤": "≤", "<": "<", "=": "=", "≠": "≠", "≥": "≥", ">": ">"}


def num(t):
    return t.val.split("#")[0]


class R:
    def __init__(self, bits):
        self.bits = bits  # binder → width
        self.notes = set()

    def e(self, t: T, top=False) -> str:
        k = t.kind
        if k == "num":
            return num(t)
        if k == "var":
            return t.val
        if k == "str":
            return t.val
        if k == "const":
            if t.val == "True":
                raise Unsupported("the statement is True: it says nothing")
            if t.val == "False":
                return "false"
            raise Unsupported(f"uses the project definition {t.val.split('.')[-1]} (no CL word)")
        if k == "if":
            c, a, b = t.args
            return f"({self.e(a)} if {self.cond(c)}, else {self.e(b)})" if not top else \
                f"{self.e(a)} if {self.cond(c)}, else {self.e(b)}"
        if k == "match":
            scrut = self.e(t.args[0])
            arms = []
            for pat, body in t.val:
                p = "any other value" if pat.kind == "var" else num(pat)
                arms.append(f"{self.e(body)} when {scrut} is {p}" if pat.kind != "var"
                            else f"{self.e(body)} for any other value")
            return "; ".join(arms)
        if k == "op":
            op = t.val
            if op in ARITH:
                a, b = t.args
                return f"{self.e(a)} {ARITH[op]} {self.e(b)}" if top else f"({self.e(a)} {ARITH[op]} {self.e(b)})"
            return self.cond(t)
        if k == "app":
            f, xs = t.val, t.args
            name = f if isinstance(f, str) else None
            if name == "toNat":
                self.notes.add("unsigned")
                return f"{self.e(xs[0])} (unsigned)"
            if name == "BitVec.ofNat":
                return f"{self.e(xs[1], top=True)}, wrapped to {num(xs[0])} bits"
            if name in ("gcd", "Nat.gcd"):
                a, b = (self.e(x).removesuffix(" (unsigned)") for x in xs)
                unsigned = all(x.kind == "app" and x.val == "toNat" for x in xs)
                return f"the greatest common divisor of {a} and {b}" + (" (unsigned)" if unsigned else "")
            if name == "sum" and xs[0].kind == "app" and xs[0].val == "List.range":
                n = self.e(xs[0].args[0])
                return f"the sum of the numbers below {n}"
            if name == "sum":
                return f"the sum of {self.e(xs[0])}"
            if name == "length":
                return f"the length of {self.e(xs[0])}"
            if name == "FVA.Wasm.Exec.le32s":
                return f"{self.e(xs[0])} as consecutive 32-bit little-endian words"
            raise Unsupported(f"no CL word for {name if name else 'an applied term'}")
        raise Unsupported(f"no CL form for {k}")

    def cond(self, t: T) -> str:
        if t.kind == "op" and t.val == "=" and t.args[1].val == "true":
            return self.cond(t.args[0])
        if t.kind == "app" and t.val in ("slt", "sle", "ult", "ule") and len(t.args) == 2:
            rel = {"slt": "<", "sle": "≤", "ult": "<", "ule": "≤"}[t.val]
            sign = "signed" if t.val[0] == "s" else "unsigned"
            return f"{self.e(t.args[0])} {rel} {self.e(t.args[1])} ({sign})"
        if t.kind == "op" and t.val in REL:
            a, b = t.args
            # BitVec's ≤ / < = unsigned order: say so when both sides are bit-vector binders
            sign = " (unsigned)" if t.val in "≤<≥>" and all(x.kind == "var" and x.val in self.bits
                                                             for x in (a, b)) else ""
            return f"{self.e(a, top=True)} {REL[t.val]} {self.e(b, top=True)}{sign}"
        if t.kind == "op" and t.val == "∧":
            return f"{self.cond(t.args[0])} and {self.cond(t.args[1])}"
        if t.kind == "const" and t.val == "False":
            raise Unsupported("a premise is False: the claim holds for no input (vacuous)")
        if t.kind == "const" and t.val == "True":
            raise Unsupported("the statement is True: it says nothing")
        raise Unsupported(f"no CL form for the condition {t.kind} {t.val}")

    def call(self, t: T) -> str:
        f = t.val
        if f == "FVA.Wasm.Exec.Returns":
            _, fn, args, res = t.args
            return f"{fn.val}({', '.join(self.e(a.args[0]) for a in args.args)}) returns " + \
                ", ".join(self.e(r.args[0], top=True) for r in res.args)
        if f == "FVA.Wasm.Exec.ReturnsAfterWrite":
            _, p, bytes_, fn, args, res = t.args
            return (f"after writing {self.e(bytes_)} at address {self.e(p)}, "
                    f"{fn.val}({', '.join(self.e(a.args[0]) for a in args.args)}) returns "
                    + ", ".join(self.e(r.args[0], top=True) for r in res.args))
        raise Unsupported(f"no CL form for {f}")

    def stmt(self, t: T) -> str:
        if t.kind == "op" and t.val == "→":
            a, b = t.args
            prem = self.call(a) if a.kind == "app" and str(a.val).startswith("FVA.Wasm.Exec.Returns") \
                else self.cond(a)
            return f"if {prem}, then {self.stmt(b)}"
        if t.kind == "app" and str(t.val).startswith("FVA.Wasm.Exec.Returns"):
            return self.call(t)
        return self.cond(t)


def render(statement: str) -> dict:
    try:
        t = parse(statement)
    except ParseError as e:
        return {"supported": False, "reason": f"unparsed: {e}"}
    try:
        binders = []
        if t.kind == "forall":
            binders, t = t.val, t.args[0]
        r = R({n for n, ty in binders if ty.kind == "app" and ty.val == "BitVec"})
        groups = {}
        for n, ty in binders:
            if ty.kind == "app" and ty.val == "BitVec":
                groups.setdefault(f"{num(ty.args[0])}-bit value", []).append(n)
            elif ty.kind == "app" and ty.val == "List" and ty.args[0].val == "BitVec":
                groups.setdefault(f"list of {num(ty.args[0].args[0])}-bit values", []).append(n)
            else:
                raise Unsupported("a binder type outside the CL")
        head = "; ".join((f"for all {k}s " if len(v) > 1 else f"for every {k} ") + ", ".join(v)
                         for k, v in groups.items())
        body = r.stmt(t)
        text = (head[0].upper() + head[1:] + ": " + body if head else body[0].upper() + body[1:]) + "."
        return {"supported": True, "text": text}
    except Unsupported as e:
        return {"supported": False, "reason": str(e)}
