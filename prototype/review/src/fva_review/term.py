"""Parser for the subset of Lean's printed terms that `fva explain` saves as a claim statement.

PROTOTYPE shortcut: IMPLEMENT reads the elaborated `Expr` itself; here the pretty-printed text is
parsed back. Unknown syntax raises ParseError (the caller reports the claim as unsupported).
"""
import re
from dataclasses import dataclass, field

TOKEN = re.compile(r"""
  (?P<ws>\s+)
 |(?P<str>"(?:[^"\\]|\\.)*")
 |(?P<num>\d+(?:\#\d+)?)
 |(?P<sym>=>|<<<|\^\^\^|≤|≥|≠|→|∧|∨|¬|∀|[()\[\],:|=<>+\-*/%])
 |(?P<field>\.[A-Za-z_][\w']*)
 |(?P<id>[A-Za-z_\u0370-\u03ff][\w'.\u0370-\u03ff]*)
""", re.X)


class ParseError(Exception):
    pass


@dataclass
class T:
    kind: str            # var, num, str, app, op, if, match, forall, list, const
    val: object = None
    args: list = field(default_factory=list)

    def __repr__(self):
        return f"T({self.kind},{self.val!r},{self.args!r})"


def tokens(s):
    out, i = [], 0
    while i < len(s):
        m = TOKEN.match(s, i)
        if not m:
            raise ParseError(f"cannot read {s[i:i+20]!r}")
        i = m.end()
        if m.lastgroup != "ws":
            out.append((m.lastgroup, m.group()))
    return out + [("eof", "")]


BIN = {"→": (25, "r"), "∨": (30, "r"), "∧": (35, "r"), "=": (50, "l"), "≠": (50, "l"),
       "≤": (50, "l"), "<": (50, "l"), "≥": (50, "l"), ">": (50, "l"), "+": (65, "l"),
       "-": (65, "l"), "*": (70, "l"), "/": (70, "l"), "%": (70, "l"), "<<<": (75, "l"),
       "^^^": (58, "l")}
STOP = {"then", "else", "with", "eof", ")", "]", ",", "|", "=>", ":"}


class P:
    def __init__(self, s):
        self.t, self.i = tokens(s), 0

    def peek(self):
        return self.t[self.i]

    def take(self, want=None):
        k, v = self.t[self.i]
        if want is not None and v != want:
            raise ParseError(f"expected {want!r}, got {v!r}")
        self.i += 1
        return k, v

    def expr(self, prec=0):
        lhs = self.prefix()
        while True:
            k, v = self.peek()
            if k == "sym" and v in BIN and BIN[v][0] >= prec:
                p, assoc = BIN[v]
                self.take()
                rhs = self.expr(p + (0 if assoc == "r" else 1))
                lhs = T("op", v, [lhs, rhs])
            else:
                return lhs

    def prefix(self):
        k, v = self.peek()
        if v == "∀":
            self.take()
            binders = []
            while self.peek()[1] == "(":
                self.take("(")
                names = []
                while self.peek()[0] == "id":
                    names.append(self.take()[1])
                self.take(":")
                ty = self.expr()
                self.take(")")
                binders += [(n, ty) for n in names]
            if not binders:  # ∀ x y : T,
                names = []
                while self.peek()[0] == "id":
                    names.append(self.take()[1])
                self.take(":")
                ty = self.expr()
                binders = [(n, ty) for n in names]
            self.take(",")
            return T("forall", binders, [self.expr()])
        if v == "¬":
            self.take()
            return T("op", "¬", [self.expr(40)])
        if v == "if":
            self.take()
            c = self.expr()
            self.take("then")
            a = self.expr()
            self.take("else")
            return T("if", None, [c, a, self.expr()])
        if v == "match":
            self.take()
            scrut = self.expr()
            self.take("with")
            arms = []
            while self.peek()[1] == "|":
                self.take("|")
                pat = self.expr()
                self.take("=>")
                arms.append((pat, self.expr()))
            return T("match", arms, [scrut])
        return self.app()

    def app(self):
        f = self.atom()
        args = []
        while True:
            k, v = self.peek()
            if k == "field":
                self.take()
                if args:  # a field binds tighter than application: it takes the last argument
                    args[-1] = T("app", v[1:], [args[-1]])
                else:
                    f = T("app", v[1:], [f])
                continue
            if k in ("id", "num", "str") and v not in STOP and v not in ("then", "else", "with") \
               or v in ("(", "["):
                args.append(self.atom())
                continue
            break
        return args_to_app(f, args)

    def atom(self):
        k, v = self.take()
        if v == "(":
            e = self.expr()
            self.take(")")
            return e
        if v == "[":
            items = []
            while self.peek()[1] != "]":
                items.append(self.expr())
                if self.peek()[1] == ",":
                    self.take(",")
            self.take("]")
            return T("list", None, items)
        if k == "num":
            return T("num", v)
        if k == "str":
            return T("str", v[1:-1])
        if k == "id":
            # x.toNat.gcd → field chain on a variable; Qualified.Name stays a constant
            parts = v.split(".")
            if parts[0][:1].islower() and len(parts) > 1 and parts[0] not in ("x",) or \
               (len(parts) > 1 and parts[0][:1].islower()):
                e = T("var", parts[0])
                for p in parts[1:]:
                    e = T("app", p, [e])
                return e
            return T("const" if "." in v or v[:1].isupper() else "var", v)
        raise ParseError(f"unexpected {v!r}")


def args_to_app(f, args):
    if not args:
        return f
    if f.kind == "const":
        return T("app", f.val, args)
    if f.kind == "app" and not f.args[1:]:  # x.gcd y = gcd x y
        return T("app", f.val, f.args + args)
    return T("app", f, args)


def parse(s: str) -> T:
    p = P(s)
    e = p.expr()
    if p.peek()[0] != "eof":
        raise ParseError(f"trailing {p.peek()[1]!r}")
    return e
