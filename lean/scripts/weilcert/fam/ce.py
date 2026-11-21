"""Tiny CE generator: build complex ring expressions over named atoms, check numerically, emit
`CE.eqv [atoms] (e1 := ..) (e2 := ..) (fun v => by cering) (fun v => by cering)`.
Atoms are Lean terms (strings); constants are Q terms (strings) with a Fraction value."""
from fractions import Fraction as F
import random

class X:
    def __init__(s, t, l, f): s.t, s.l, s.f = t, l, f
    def __add__(s, o): o = lift(o); return X(f"(.add {s.t} {o.t})", f"({s.l} + {o.l})", lambda e: cadd(s.f(e), o.f(e)))
    def __radd__(s, o): return lift(o) + s
    def __mul__(s, o): o = lift(o); return X(f"(.mul {s.t} {o.t})", f"({s.l} * {o.l})", lambda e: cmul(s.f(e), o.f(e)))
    def __rmul__(s, o): return lift(o) * s
    def __neg__(s): return X(f"(.neg {s.t})", f"(-{s.l})", lambda e: (-s.f(e)[0], -s.f(e)[1]))
    def __sub__(s, o): return s + (-lift(o))

def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
def cmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])

def K(q, val):
    v = F(val)
    return X(f"(.const ({q}))", f"(ofR (R.ofQ ({q})))", lambda e: (v, F(0)))
I = X(".ci", "cI", lambda e: (F(0), F(1)))
def lift(o): return o if isinstance(o, X) else K(str(o), o)

class Atoms:
    def __init__(s): s.names = []
    def __call__(s, lean):
        i = len(s.names); s.names.append(lean)
        return X(f"(.var {i})", lean, lambda e, i=i: e[i])

def strip(x): return x[1:-1] if x.startswith('(') and x.endswith(')') else x

def eqv(atoms, lhs, rhs, tac="cering", trials=6):
    n = len(atoms.names)
    for _ in range(trials):
        e = [(F(random.randint(-30, 30), random.randint(1, 7)), F(random.randint(-30, 30), random.randint(1, 7))) for _ in range(n)]
        assert lhs.f(e) == rhs.f(e), ("FAIL", lhs.l, rhs.l)
    return (f"CE.eqv [{', '.join(atoms.names)}] (e1 := {strip(lhs.t)})\n      (e2 := {strip(rhs.t)})\n"
            f"      (fun v => by {tac}) (fun v => by {tac})")
