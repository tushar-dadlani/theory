"""L2.1: the coefficient q with f4_b(X + r) - f4_{b'}(X) = q * (4 b8 - b2 b6 + b4^2).

Tiny multivariate polynomial arithmetic (dict of exponent tuples), variables X, r, b2, b4, b6, b8.
Divides by the relation treating b8 as the leading variable (the relation is linear in b8 with
coefficient 4). Prints q.  Run: python3 -I scripts/explore/sp_nonzero/l2_f4_quot.py  (< 1 s)
"""
from fractions import Fraction

V = ["X", "r", "b2", "b4", "b6", "b8"]


def var(n):
    e = [0] * 6
    e[V.index(n)] = 1
    return {tuple(e): Fraction(1)}


def const(c):
    return {(0,) * 6: Fraction(c)} if c else {}


def add(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + v
        if out[k] == 0:
            del out[k]
    return out


def neg(p):
    return {k: -v for k, v in p.items()}


def mul(p, q):
    out = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            out[k] = out.get(k, 0) + v1 * v2
            if out[k] == 0:
                del out[k]
    return out


def pw(p, n):
    out = const(1)
    for _ in range(n):
        out = mul(out, p)
    return out


def sc(c, p):
    return mul(const(c), p)


X, r, b2, b4, b6, b8 = [var(n) for n in V]


def f4(b, x):
    c2, c4, c6, c8 = b
    terms = [sc(2, pw(x, 6)), mul(c2, pw(x, 5)), sc(5, mul(c4, pw(x, 4))), sc(10, mul(c6, pw(x, 3))),
             sc(10, mul(c8, pw(x, 2))), mul(add(mul(c2, c8), neg(mul(c4, c6))), x),
             add(mul(c4, c8), neg(mul(c6, c6)))]
    out = {}
    for t in terms:
        out = add(out, t)
    return out


bp = (add(b2, sc(12, r)), add(add(b4, mul(r, b2)), sc(6, mul(r, r))),
      add(add(add(b6, sc(2, mul(r, b4))), mul(mul(r, r), b2)), sc(4, pw(r, 3))),
      add(add(add(add(b8, sc(3, mul(r, b6))), sc(3, mul(mul(r, r), b4))), mul(pw(r, 3), b2)), sc(3, pw(r, 4))))
d = add(f4((b2, b4, b6, b8), add(X, r)), neg(f4(bp, X)))
# divide d by rel = 4 b8 - b2 b6 + b4^2, eliminating b8
rel = add(add(sc(4, b8), neg(mul(b2, b6))), mul(b4, b4))
q = {}
rem = dict(d)
i8 = V.index("b8")
while True:
    ks = [k for k in rem if k[i8] > 0]
    if not ks:
        break
    k = max(ks, key=lambda k: k[i8])
    c = rem[k]
    mono = list(k)
    mono[i8] -= 1
    t = {tuple(mono): c / 4}
    q = add(q, t)
    rem = add(rem, neg(mul(t, rel)))
print("remainder zero:", rem == {})


def show(p):
    out = []
    for k, v in sorted(p.items()):
        m = "*".join(f"{n}^{e}" if e > 1 else n for n, e in zip(V, k) if e)
        out.append(f"({v})" + ("*" + m if m else ""))
    return " + ".join(out)


print("q =", show(q))
