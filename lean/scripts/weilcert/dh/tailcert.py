"""Telescoping tail certificates for sum_{k>j} t(k), t a rational function of y = 4k+1.

For index j the tail starts at k = j+1, i.e. at y = 4j+5, x = y/4 (EM variable).
We solve F(x) - F(x+1) = f(x) formally in u = 1/x, truncate, add +-eps*u^E, and
write T(j) = P(y) / (d * y^E) with P in Z[y].  Checks (all as polynomials in m, j = N+m,
with nonnegative integer coefficients):
  upper:  t(j+1) + TU(j+1) <= TU(j),   TU(j) >= 0
  lower:  TL(j) <= t(j+1) + TL(j+1),   TL(N+m) * (m+1) <= C (i.e. TL(N+m) <= C/(m+1))
"""
from fractions import Fraction as Fr
from math import comb, lcm
import sys

# ---------- integer/rational polynomials as coefficient lists (low degree first) ----------
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def pneg(a): return [-c for c in a]
def psub(a, b): return padd(a, pneg(b))
def pmul(a, b):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0: continue
        for k, y in enumerate(b): r[i + k] += x * y
    return r
def ppow(a, e):
    r = [1]
    for _ in range(e): r = pmul(r, a)
    return r
def pcomp(a, b):  # a(b(m))
    r = []
    for c in reversed(a): r = padd(pmul(r, b), [c])
    return r
def ptrim(a):
    a = list(a)
    while a and a[-1] == 0: a.pop()
    return a
def peval(a, v): return sum(c * v ** i for i, c in enumerate(a))

def binom_neg(i, l):  # binom(-i, l)
    return (-1) ** l * comb(i + l - 1, l)

def formal_F(fcoef, K):
    """fcoef[n] = coefficient of u^n in f (n>=0); return a[1..K] with F = sum a_i u^i."""
    a = {}
    for n in range(2, K + 2):
        s = Fr(fcoef.get(n, 0))
        for i in range(1, n - 1):
            s += a[i] * binom_neg(i, n - i)
        a[n - 1] = s / (n - 1)
    return a

def make_T(a, K, eps, E):
    """T = sum_{i<=K} a_i u^i + eps u^E with u = 4/y: return (P in Z[y], d) with T = P(y)/(d y^E)."""
    # coefficient of y^{E-i}: a_i 4^i ; eps 4^E at y^0
    coeffs = {}
    for i in range(1, K + 1):
        coeffs[E - i] = coeffs.get(E - i, 0) + a[i] * 4 ** i
    coeffs[0] = coeffs.get(0, 0) + Fr(eps) * 4 ** E
    d = 1
    for c in coeffs.values(): d = lcm(d, Fr(c).denominator)
    P = [0] * (E + 1)
    for k, c in coeffs.items(): P[k] = int(c * d)
    return ptrim(P), d

def check(name, tA, tB, a, K, eps, E, N, sign, C=None):
    """t(j+1) = tA(y)/tB(y) with y = 4j+5. Returns dict or None if a check fails."""
    P, d = make_T(a, K, sign * eps, E)
    y = [4 * N + 5, 4]            # y as poly in m
    y4 = [4 * N + 9, 4]
    Py = pcomp(P, y); Py4 = pcomp(P, y4)
    yE = ppow(y, E); y4E = ppow(y4, E)
    B = pcomp(tB, y); A = pcomp(tA, y)
    # inequality  A/B + Py4/(d y4E) <= Py/(d yE)  <=>  A d yE y4E + Py4 B yE <= Py B y4E   (times d B yE y4E)
    lhs = padd(pmul(pmul([A[0]] if len(A)==1 else A, [d]), pmul(yE, y4E)), pmul(pmul(Py4, B), yE))
    rhs = pmul(pmul(Py, B), y4E)
    R = ptrim(psub(rhs, lhs) if sign > 0 else psub(lhs, rhs))
    ok = all(c >= 0 for c in R)
    res = dict(P=P, d=d, E=E, R=R, ok=ok)
    if sign > 0:
        ok2 = all(c >= 0 for c in Py); res['ok'] = ok and ok2
    else:
        # TL(N+m) (m+1) <= C  <=>  Py (m+1) <= C d yE
        if C is None:
            C = 1
            while True:
                R2 = ptrim(psub(pmul([C * d], yE), pmul(Py, [1, 1])))
                if all(c >= 0 for c in R2): break
                C *= 2
        R2 = ptrim(psub(pmul([C * d], yE), pmul(Py, [1, 1])))
        res['C'] = C; res['R2'] = R2; res['ok'] = ok and all(c >= 0 for c in R2)
    return res

def Tval(P, d, E, j):
    y = 4 * j + 5
    return Fr(peval(P, y), d * y ** E)

if __name__ == '__main__':
    import mpmath as mp
    mp.mp.dps = 40
    which = sys.argv[1]
    K = int(sys.argv[2]); N = int(sys.argv[3])
    if which in ('z3', 'z4'):
        s = int(which[1]); fco = {s: 1}; tA = [4 ** s]; tB = [0] * s + [1]
        exact = mp.zeta(s, mp.mpf(1) / 4)
    else:  # S
        fco = {l + 1: -Fr(-3, 4) ** l for l in range(1, 60)}; tA = [12]; tB = [0, 3, 1]
        exact = -mp.pi / 2 - 3 * mp.log(2)
    a = formal_F(fco, K + 2)
    E = K + 1
    best = None
    for eps in [Fr(2)**(-k) for k in range(-6, 40)]:
        U = check(which, tA, tB, a, K, eps, E, N, +1)
        L = check(which, tA, tB, a, K, eps, E, N, -1)
        if U['ok'] and L['ok']:
            TU = Tval(U['P'], U['d'], E, N); TL = Tval(L['P'], L['d'], E, N)
            best=(eps, float(TU-TL), len(U['R'])-1, L['C'])
    print(which, K, N, best)
