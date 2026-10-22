"""Generate `Cx.Eqv lhs rhs` proofs by reflection, componentwise (scripts/cxre.py).

Build both sides with the helpers below, mirroring the Lean term exactly (Cx `+`, `-`, `*`;
`ofR` of a real atom; `ofR (R.ofQ q)` constants).  `eqv_term(lhs, rhs, atoms)` prints
`⟨RE.eqv [...] (e1 := ...) (e2 := ...) fun v => by TAC, RE.eqv ...⟩`, where the RE trees are the
real and imaginary parts as Lean computes them definitionally:
  (z * w).re = z.re * w.re + -(z.im * w.im),  (z * w).im = z.re * w.im + z.im * w.re.
"""

class E:
    def __init__(s, re, im): s.re, s.im = re, im
    def __add__(s, o): return E(('add', s.re, o.re), ('add', s.im, o.im))
    def __neg__(s): return E(('neg', s.re), ('neg', s.im))
    def __mul__(s, o):
        return E(('add', ('mul', s.re, o.re), ('neg', ('mul', s.im, o.im))),
                 ('add', ('mul', s.re, o.im), ('mul', s.im, o.re)))

class Atoms:
    def __init__(s): s.lst = []
    def idx(s, lean):
        if lean not in s.lst: s.lst.append(lean)
        return s.lst.index(lean)
    def c(s, lean):
        """a complex atom `z` (a Lean term of type Cx)"""
        return E(('var', s.idx(f'({lean}).re')), ('var', s.idx(f'({lean}).im')))
    def r(s, lean):
        """`ofR x` for a real atom `x`"""
        return E(('var', s.idx(lean)), ('const', '0'))

def q(qq):
    """`ofR (R.ofQ qq)`"""
    return E(('const', qq), ('const', '0'))

def show(t):
    k = t[0]
    if k == 'var': return f'(.var {t[1]})'
    if k == 'const': return f'(.const {t[1]})'
    if k == 'neg': return f'(.neg {show(t[1])})'
    return f'(.{k} {show(t[1])} {show(t[2])})'

def eqv_term(lhs, rhs, atoms, tac='qringc'):
    lst = ', '.join(atoms.lst)
    parts = []
    for a, b in ((lhs.re, rhs.re), (lhs.im, rhs.im)):
        parts.append(f'RE.eqv [{lst}]\n      (e1 := {show(a)})\n      (e2 := {show(b)})\n      fun v => by {tac}')
    return '⟨' + ',\n    '.join(parts) + '⟩'
