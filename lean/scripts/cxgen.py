"""Generate the componentwise `RE.eqv` proofs of complex (`Cx`) ring identities.

Used for `TDLean/Constructive/CxRules.lean`: a complex expression built from `V(i)`, `add`, `neg`,
`mul`, `sub` is split into real and imaginary parts exactly as `Cx`'s `+`, `-`, `*` unfold, and
`eqv_proof(names, lhs, rhs)` prints the Lean term `⟨RE.eqv … (re), RE.eqv … (im)⟩`.
"""
# Generate RE expressions for the real and imaginary parts of a complex expression.
# expr: ('v', i) | ('add', a, b) | ('neg', a) | ('mul', a, b) | ('one',) | ('zero',)
def part(e, p):  # p = 0 re, 1 im
    t = e[0]
    if t == 'v':
        return f"(.var {2*e[1]+p})"
    if t == 'one':
        return "(.const 1)" if p == 0 else "(.const 0)"
    if t == 'zero':
        return "(.const 0)"
    if t == 'conj':
        return part(e[1], 0) if p == 0 else f"(.neg {part(e[1], 1)})"
    if t == 'ofR':  # ⟨x, 0⟩ for a real part x of a complex variable: ('ofR', a, q)
        return part(e[1], e[2]) if p == 0 else "(.const 0)"
    if t == 'c':  # a complex constant given by its two RE parts
        return e[1] if p == 0 else e[2]
    if t == 'add':
        return f"(.add {part(e[1],p)} {part(e[2],p)})"
    if t == 'neg':
        return f"(.neg {part(e[1],p)})"
    if t == 'mul':
        a, b = e[1], e[2]
        if p == 0:
            return f"(.add (.mul {part(a,0)} {part(b,0)}) (.neg (.mul {part(a,1)} {part(b,1)})))"
        return f"(.add (.mul {part(a,0)} {part(b,1)}) (.mul {part(a,1)} {part(b,0)}))"
    raise ValueError(t)

def wrap(text, first, indent, width=98):
    """Greedy wrap of a term at spaces; continuation lines get `indent` spaces."""
    words, lines, cur = text.split(" "), [], first
    for w in words:
        if len(cur) + 1 + len(w) > width and cur.strip():
            lines.append(cur)
            cur = " " * indent + w
        else:
            cur = (cur + " " + w) if cur.strip() else (cur + w)
    lines.append(cur)
    return "\n".join(lines)

def eqv_proof(names, lhs, rhs, indent="    ", tac=None):
    """Lean term proving Cx.Eqv lhs rhs for complex variables `names`."""
    vs = ", ".join(f"{n}.re, {n}.im" for n in names)
    tac = tac or "fun v => by qring"
    out = []
    for p in (0, 1):
        e1 = wrap(f"(e1 := {part(lhs,p)})", indent + "  ", len(indent) + 4)
        e2 = wrap(f"(e2 := {part(rhs,p)})", indent + "  ", len(indent) + 4)
        head = wrap(f"RE.eqv [{vs}]", "", len(indent) + 4, width=96 - len(indent))
        out.append(f"{head}\n{e1}\n{e2}\n{indent}  {tac}")
    return "⟨" + (",\n" + indent).join(out) + "⟩"

def V(i): return ('v', i)
def add(a, b): return ('add', a, b)
def neg(a): return ('neg', a)
def mul(a, b): return ('mul', a, b)
def sub(a, b): return add(a, neg(b))
