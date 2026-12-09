"""Rank-2 cube sums x^3 + y^3 = p, p = 1 (mod 9): data for lean/TDLean/Audit/BridgeBSDCubeR2*.lean.

E = Ecs p : Y^2 = X^3 - 432 p^2, kappa(Y) = Y + 12p sqrt(-3) in K^x/K^x3, K = Q(sqrt(-3)).
p = pi pibar, pi = a + b omega, r = omega mod pi.  For p = 1 (mod 9) zeta = chi(r) = 1, so the local
step of BridgeBSDCubeR1SplitImg no longer pins the unit part: the image lies in <xi, omega>,
xi = pi pibar^2 (a0 = 0), a group of order 9.

1. Two points P1, P2: small primitive solutions of x^3 + y^3 = p z^3 (search), (X, Y) = W(x, y).
2. Their classes: kappa(Y) = xi^k1 omega^k2 gamma^3 (exact cube test in K); the class vectors must
   be independent mod 3.
3. Non-cube certificates: for each (e1, e2) != (0, 0) in {0,1,2}^2, c = xi^e1 omega^e2 = c1 + c2 s,
   N(c) = p^(3 e1); if gamma^3 = c then t = 2 Re(gamma) is an integer root of
   t^3 - 3 p^e1 t - 2 c1; a prime l such that this cubic has no root mod l certifies c not in K^x3.

Run: python3 -I r2_points.py
"""
import math
from fractions import Fraction as F
from math import gcd

TARGETS = [19, 37, 127, 163, 271, 379, 397, 433]
BD = {}


def km(u, v):
    return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def kpow(u, n):
    t = (F(1), F(0))
    for _ in range(n):
        t = km(t, u)
    return t


def kinv(u):
    n = u[0] ** 2 + 3 * u[1] ** 2
    return (u[0] / n, -u[1] / n)


def iota(a, b):  # a + b omega
    return (F(a) - F(b, 2), F(b, 2))


OM = iota(0, 1)


def icbrt(n):
    if n < 0:
        m = icbrt(-n)
        return None if m is None else -m
    x = int(round(n ** (1 / 3))) if n < 10 ** 45 else int(round(float(n) ** (1 / 3)))
    for d in range(-3, 4):
        if (x + d) ** 3 == n:
            return x + d
    lo, hi = 0, 1
    while hi ** 3 < n:
        hi *= 2
    while lo < hi:
        m = (lo + hi) // 2
        if m ** 3 < n:
            lo = m + 1
        else:
            hi = m
    return lo if lo ** 3 == n else None


def qcbrt(q):
    q = F(q)
    a, b = icbrt(q.numerator), icbrt(q.denominator)
    if a is None or b is None or a ** 3 != q.numerator or b ** 3 != q.denominator:
        return None
    return F(a, b)


def kcbrt(t):
    """A cube root of t in K, or None (exact)."""
    n = qcbrt(t[0] ** 2 + 3 * t[1] ** 2)
    if n is None:
        return None
    # u: 4u^3 - 3nu - t1 = 0 (three real roots), v: 3u^2 v - 3 v^3 = t2
    c1 = t[0]
    nf, cf = float(n), float(c1)
    R = math.sqrt(nf)
    cosarg = max(-1.0, min(1.0, cf / (R ** 3)))
    th = math.acos(cosarg)
    for j in range(3):
        u0 = R * math.cos((th + 2 * math.pi * j) / 3)
        for den in range(1, 2000):
            u = F(round(u0 * den), den)
            if 4 * u ** 3 - 3 * n * u == c1:
                v2 = (n - u * u) / 3
                v = qcbrt(v2 ** 3) if v2 >= 0 else None
                # v2 must be a rational square
                if v2 < 0:
                    continue
                vn, vd = math.isqrt(v2.numerator), math.isqrt(v2.denominator)
                if vn * vn != v2.numerator or vd * vd != v2.denominator:
                    continue
                for sg in (1, -1):
                    g = (u, sg * F(vn, vd))
                    if kpow(g, 3) == (F(t[0]), F(t[1])):
                        return g
                break
    return None


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = 3 * x1 * x1 / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, -(lam * (x3 - x1) + y1))


def W(p, x, y, z):
    """(x/z)^3 + (y/z)^3 = p  ->  (X, Y) on Y^2 = X^3 - 432 p^2."""
    x, y = F(x, z), F(y, z)
    return (12 * p / (x + y), 36 * p * (x - y) / (x + y))


def consts(p):
    a, b = next((a, b) for a in range(1, p) for b in range(-p, 0) if a * a - a * b + b * b == p)
    r = next(r for r in range(p) if (r * r + r + 1) % p == 0 and (a + b * r) % p == 0)
    assert pow(r, (p - 1) // 3, p) == 1
    pi, pib = iota(a, b), iota(a - b, -b)
    xi = km(pi, km(pib, pib))
    return dict(a=a, b=b, r=r, xi=xi)


def kap(p, Y):
    return (F(Y), F(12 * p))


def cls(p, xi, Y):
    t = kap(p, Y)
    for k1 in range(3):
        for k2 in range(3):
            c = km(kpow(xi, k1), kpow(OM, k2))
            g = kcbrt(km(t, kinv(c)))
            if g is not None:
                return (k1, k2, g)
    return None


def search(p, N):
    sols = []
    for z in range(1, N):
        for x in range(-4 * N, 4 * N):
            s = p * z ** 3 - x ** 3
            y = icbrt(s)
            if y is not None and y ** 3 == s and gcd(gcd(abs(x), abs(y)), z) == 1 and x >= y and x + y != 0:
                sols.append((x, y, z))
    return sols


def wm(u, v):
    """(x + y w)(x' + y' w) in Z[w], w^2 = -1 - w."""
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])


def wpow(u, n):
    t = (1, 0)
    for _ in range(n):
        t = wm(t, u)
    return t


def desc_search(p, c, B):
    """Descent-guided search on the Selmer element c = xi^k1 w^k2 (in Z[w], w-basis): points with
    kappa(Y) = c gamma^3, gamma = (m + n w)/t.  The w-coefficient of c (m + n w)^3 must be
    24 p t^3 (Im = (w-coeff)/2 = 12 p t^3)."""
    out = []
    for m in range(-B, B + 1):
        for n in range(-B, B + 1):
            if gcd(m, n) != 1:
                continue
            g = (m, n)
            g3 = wm(g, wm(g, g))
            x, y = wm(c, g3)
            if y == 0:
                continue
            q = F(y, 24 * p)
            t = qcbrt(q)
            if t is None:
                continue
            # kappa(Y) = c (g/t)^3: Y = Re = (x - y/2)/t^3
            Y = (F(x) - F(y, 2)) / t ** 3
            Nc = c[0] ** 2 - c[0] * c[1] + c[1] ** 2
            Ng = m * m - m * n + n * n
            X = qcbrt(F(Nc)) * Ng / t ** 2
            assert Y ** 2 == X ** 3 - 432 * p * p
            out.append((X, Y, (m, n, t)))
    return out


def primes(n):
    return [q for q in range(5, n) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def cert(p, xi):
    out = {}
    for e1 in range(3):
        for e2 in range(3):
            if (e1, e2) == (0, 0):
                continue
            c = km(kpow(xi, e1), kpow(OM, e2))
            N0 = p ** e1
            assert c[0] ** 2 + 3 * c[1] ** 2 == N0 ** 3
            C = 2 * c[0]
            assert C.denominator == 1
            C = int(C)
            ell = next(q for q in primes(400) if all((t ** 3 - 3 * N0 * t - C) % q for t in range(q)))
            out[(e1, e2)] = (c, N0, C, ell)
    return out


def analyse(p, verbose=False):
    """(consts, two points with independent classes, non-cube certificates)."""
    c = consts(p)
    xi = c["xi"]
    pts = {}
    for (x, y, z) in search(p, 25):
        P = W(p, x, y, z)
        assert P[1] ** 2 == P[0] ** 3 - 432 * p * p
        k = cls(p, xi, P[1])
        assert k is not None, (p, x, y, z)
        pts.setdefault(P, ((x, y, z), P, k))
    pi_w, pib_w = (c["a"], c["b"]), (c["a"] - c["b"], -c["b"])
    xi_w = wm(pi_w, wm(pib_w, pib_w))
    for k1 in range(3):
        for k2 in range(3):
            if (k1, k2) == (0, 0):
                continue
            cc = wm(wpow(xi_w, k1), wpow((0, 1), k2))
            for (X, Y, gg) in desc_search(p, cc, BD.get(p, 60)):
                k = cls(p, xi, Y)
                assert k is not None and k[:2] == (k1, k2)
                pts.setdefault((X, Y), (("desc", k1, k2, gg), (X, Y), k))
    pts = sorted(pts.values(), key=lambda t: (max(abs(t[1][0].numerator), t[1][0].denominator), abs(t[1][1])))
    chosen = None
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            (a1, b1), (a2, b2) = pts[i][2][:2], pts[j][2][:2]
            if (a1 * b2 - a2 * b1) % 3:
                chosen = (pts[i], pts[j])
                break
        if chosen:
            break
    assert chosen, p
    if verbose:
        print(f"p = {p} (mod 9 = {p % 9}): pi = {c['a']} + ({c['b']})w, r = {c['r']}, xi = pi pibar^2 = {xi}")
        for t in pts[:8]:
            print("    point", t[0], "X =", t[1][0], "Y =", t[1][1], "class (k1,k2) =", t[2][:2])
        for t in chosen:
            print("  CHOSEN", t[0], "X =", t[1][0], "Y =", t[1][1], "class", t[2][:2], "gamma", t[2][2])
    certs = cert(p, xi)
    if verbose:
        for e, (cc, N0, C, ell) in certs.items():
            print("  non-cube", e, "c =", cc, "N0 =", N0, "C =", C, "l =", ell)
    return c, chosen, certs


def main():
    for p in TARGETS:
        analyse(p, verbose=True)


if __name__ == "__main__":
    main()
