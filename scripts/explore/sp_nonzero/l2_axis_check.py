"""L2.3 sanity check of the intended instance of the named input `AxisU P` (HeckeC3FOff).

Good model (a1..a6) = (1-i, -i, 1-2i, 2i, 1+i), b = (-6i, -1+i, 1, -i); x-only EDS f_n (edsW recursion).
For p = a^2 + b^2 (one of a, b even):
  Z(X) = phi_a psi_b^2 + phi_b psi_a^2 - i psi_a^2 psi_b^2,
  psi_n^2 = B f_n^2 (n even), f_n^2 (n odd); phi_n = X psi_n^2 - psi_{n+1} psi_{n-1}.
Checks: deg Z = p - 1 with lc p; Z(i - X) = Z(X); Z divides f_p = psi_p over Q(i) with quotient of degree
(p-1)^2/2, leading coefficient 1 and coefficients in Z[i][1/p]; Z and f_p descend to u = X^2 - iX
(degrees (p-1)/2 and (p^2-1)/4).
Run: python3 -I scripts/explore/sp_nonzero/l2_axis_check.py   (about 10 s)
"""
from fractions import Fraction as Fr


def gm(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def ga(a, b):
    return (a[0] + b[0], a[1] + b[1])


def trim(p):
    while p and p[-1] == (0, 0):
        p = p[:-1]
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return trim([ga(p[k] if k < len(p) else (0, 0), q[k] if k < len(q) else (0, 0)) for k in range(n)])


def pneg(p):
    return [(-a, -b) for a, b in p]


def psub(p, q):
    return padd(p, pneg(q))


def pmul(p, q):
    if not p or not q:
        return []
    out = [(0, 0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == (0, 0):
            continue
        for j, b in enumerate(q):
            out[i + j] = ga(out[i + j], gm(a, b))
    return trim(out)


def sc(c, p):
    return trim([gm(c, a) for a in p])


I = (0, 1)
b2, b4, b6, b8 = (0, -6), (-1, 1), (1, 0), (0, -1)
X = [(0, 0), (1, 0)]


def poly(cs):
    return trim([c if isinstance(c, tuple) else (c, 0) for c in cs])


B = poly([b6, gm((2, 0), b4), b2, 4])
f3 = poly([b8, gm((3, 0), b6), gm((3, 0), b4), b2, 3])
f4 = poly([ga(gm(b4, b8), (-1, 0)), ga(gm(b2, b8), gm((-1, 0), gm(b4, b6))), gm((10, 0), b8), gm((10, 0), b6),
           gm((5, 0), b4), b2, 2])
B2 = pmul(B, B)
memo = {0: [], 1: [(1, 0)], 2: [(1, 0)], 3: f3, 4: f4}


def f(n):
    if n in memo:
        return memo[n]
    if n % 2 == 1:
        m = (n - 1) // 2
        if m % 2 == 0:
            r = psub(pmul(B2, pmul(f(m + 2), pmul(f(m), pmul(f(m), f(m))))), pmul(f(m - 1), pmul(f(m + 1), pmul(f(m + 1), f(m + 1)))))
        else:
            r = psub(pmul(f(m + 2), pmul(f(m), pmul(f(m), f(m)))), pmul(B2, pmul(f(m - 1), pmul(f(m + 1), pmul(f(m + 1), f(m + 1))))))
    else:
        m = n // 2
        r = pmul(f(m), psub(pmul(f(m + 2), pmul(f(m - 1), f(m - 1))), pmul(f(m - 2), pmul(f(m + 1), f(m + 1)))))
    memo[n] = r
    return r


def psi2(n):
    return pmul(B, pmul(f(n), f(n))) if n % 2 == 0 else pmul(f(n), f(n))


def pp(n):  # psi_{n+1} psi_{n-1}
    return pmul(B, pmul(f(n + 1), f(n - 1))) if n % 2 == 1 else pmul(f(n + 1), f(n - 1))


def phi(n):
    return psub(pmul(X, psi2(n)), pp(n))


def compose_refl(p):
    """p(i - X)"""
    out = []
    pw = [(1, 0)]
    base = [I, (-1, 0)]
    for c in p:
        out = padd(out, sc(c, pw))
        pw = pmul(pw, base)
    return out


def gdiv(a, b):
    """exact Gaussian rational division a / b, as pair of Fractions"""
    n = b[0] * b[0] + b[1] * b[1]
    num = gm(a, (b[0], -b[1]))
    return (Fr(num[0], n), Fr(num[1], n))


def pdivmod(p, q):
    """division over Q(i); coefficients as Fraction pairs"""
    p = [(Fr(a), Fr(b)) for a, b in p]
    q = [(Fr(a), Fr(b)) for a, b in q]
    out = [(Fr(0), Fr(0))] * (len(p) - len(q) + 1)
    lq = q[-1]
    nq = lq[0] ** 2 + lq[1] ** 2
    while len(p) >= len(q) and any(c != (0, 0) for c in p):
        c = p[-1]
        num = gm(c, (lq[0], -lq[1]))
        t = (num[0] / nq, num[1] / nq)
        k = len(p) - len(q)
        out[k] = t
        for j, qc in enumerate(q):
            p[k + j] = (p[k + j][0] - gm(t, qc)[0], p[k + j][1] - gm(t, qc)[1])
        while p and p[-1] == (0, 0):
            p = p[:-1]
    return out, p


def descend_deg(p):
    """if p(X) = Q(X^2 - iX), return deg Q (else None)"""
    if compose_refl(p) != p:
        return None
    return (len(p) - 1) // 2


for p, a, b in [(5, 1, 2), (13, 3, 2), (17, 1, 4), (29, 5, 2), (41, 5, 4)]:
    Z = padd(padd(pmul(phi(a), psi2(b)), pmul(phi(b), psi2(a))), sc((0, -1), pmul(psi2(a), psi2(b))))
    fp = f(p)
    Q, R = pdivmod(fp, Z)
    dens = set()
    for c in Q:
        for x in c:
            d = x.denominator
            while d % p == 0:
                d //= p
            dens.add(d)
    print(f"p={p} (a,b)=({a},{b}): deg Z={len(Z)-1} lc Z={Z[-1]}; Z(i-X)=Z(X): {compose_refl(Z) == Z}; "
          f"deg f_p={len(fp)-1} lc={fp[-1]}; remainder zero: {R == []}; deg Q={len(Q)-1} (want {(p-1)**2//2}); "
          f"lc Q={Q[-1]}; denominators prime-to-p parts: {dens}; descend: Z->{descend_deg(Z)}, f_p->{descend_deg(fp)}")
