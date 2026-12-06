"""Referee check of docs/sp_nonzero_probe_p1.md section 6, INDEPENDENT of the mod-l machinery
(scripts/explore/l4/probe_modl.py) used by the p1_*.py scripts.

Everything here is computed from the analytic uniformisation of E : y^2 = x^3 - x with the REAL lattice
Z[i] (after scaling by varpi):  x(u) = (theta_3(pi u)/theta_1(pi u))^2, nome q = e^{-pi}  (checked at start:
doubling formula, x(iu) = -x(u), x((1+i)u) = (x^2-1)/(2ix)).  The p-torsion point P = 1/p is REAL, labels are
CRT coordinates (x, y) = (beta mod pi, beta mod pibar) of beta = a + b i, u = beta/p.

  w(beta) = (1+i)(x(u)^2 - 1)/(x(u)^2 + 1)                    (orbit unit, c5_scoping (ORB))
  W_H = sum_{O in H} w_O,  W_pi = sum_{O in E[pi]-0} (x/p) w_O,  W_pibar likewise,
  V = ((pibar-1)/4) W_pi + ((pi-1)/4) W_pibar,  W = W_H - (N(pi-1)/16)(1+i) - V.

Checks per prime p = 1 mod 8:
  C1  c(w_O) = -i w_{conj O}:   max |conj w(x,y) + i w(y,x)| over ALL off-axis and axis orbits
  C2  w^2 = -x((1+i)P)/x(2P)                               (sampled)
  C3  S := 16 W / ((1+i) sqrt p) is (numerically) a rational integer, equals +-S_p (Birch's sum, kappa
      recursion, computed here independently), and v2(S_p) = 4 iff delta = 1 where
      delta = 1 iff p is NOT of the form x^2 + 32 y^2 (checked by brute force), and also iff
      N(pi-1)/16 is odd
  C4  c(W_pi) = -i W_pibar
  C5  the 4 K-conjugates W_H^g, V^g (g in {1,(n,1),(1,n),(n,n)}, n a non-square): exact characteristic
      polynomial over Q(i) (coefficients recognised as Gaussian integers / p^e), Newton polygon at (1+i):
      multiset of ord_2 over the 4 conjugates (= over all places above 2)

usage: python3 -I review_analytic.py P1 [P2 ...]    (HEH_MPMATH=/dir/containing/mpmath if needed)
       env REVIEW_DPS (default 50)
"""
import math
import os
import sys
from fractions import Fraction as F

try:
    import mpmath  # noqa: F401
except ImportError:
    _p = os.environ.get("HEH_MPMATH")
    if _p:
        sys.path.insert(0, _p)
    import mpmath  # noqa: F401
from mpmath import mp, mpc, mpf, jtheta, exp, pi, sqrt, conj, nint, floor

I = mpc(0, 1)


def setup(dps):
    mp.dps = dps
    global Q
    Q = exp(-pi)


def X(u):
    # reduce mod Z[i] for speed / stability
    u = mpc(u.real - floor(u.real), u.imag - floor(u.imag))
    return (jtheta(3, pi * u, Q) / jtheta(1, pi * u, Q)) ** 2


def selftest():
    u = mpc('0.1234', '0.0567')
    x = X(u)
    e1 = abs(X(2 * u) - (x * x + 1) ** 2 / (4 * x * (x * x - 1)))
    e2 = abs(X(I * u) + x)
    e3 = abs(X((1 + I) * u) - (x * x - 1) / (2 * I * x))
    assert max(e1, e2, e3) < mpf(10) ** (-mp.dps + 8), (e1, e2, e3)


def primary(p):
    for b in range(0, math.isqrt(p) + 1, 2):
        a = math.isqrt(p - b * b)
        if a * a == p - b * b and a % 2:
            for sa in (a, -a):
                for sb in (b, -b):
                    # pi - 1 divisible by 2+2i  <=>  (sa-1) + sb i = (2+2i)(c+di)
                    x, y = sa - 1, sb
                    if (x + y) % 4 == 0 and (y - x) % 4 == 0:
                        return sa, sb


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def is_x2_32y2(p):
    y = 1
    while 32 * y * y < p:
        r = p - 32 * y * y
        s = math.isqrt(r)
        if s * s == r:
            return True
        y += 1
    return False


# Birch's sum S_p (same recursion as Lean K41.S), re-implemented
IP = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def kap(a, q):
    k = (2 * a + q) // (2 * q)
    r = a - k * q
    u = IP[k % 4]
    if r == 0:
        return u
    z = kap(-q, 2 * r) if r > 0 else kap(q, -2 * r)
    s, t = 1 - z[0], -z[1]
    return (u[0] * s - u[1] * t, u[0] * t + u[1] * s)


def birch(p):
    re = im = 0
    for a in range(1, p):
        c = kap(4 * a, p)
        s = leg(a, p)
        re += s * c[0]
        im += s * c[1]
    return re, im


def v2(n):
    if n == 0:
        return math.inf
    n = abs(n)
    return (n & -n).bit_length() - 1


def ordg(c):
    """ord_2 of a Gaussian integer (A, B) (ord(1+i) = 1/2)."""
    A, B = c
    if A == 0 and B == 0:
        return math.inf
    return F(v2(A * A + B * B), 2)


def newton(coeffs):
    pts = [(k, ordg(c)) for k, c in enumerate(coeffs) if ordg(c) != math.inf]
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    out = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        out.append((str(-(F(y2 - y1) / (x2 - x1))), x2 - x1))
    if pts[0][0] > 0:
        out.append(('inf', pts[0][0]))
    return sorted(out)


def charpoly_exact(vals, p):
    """prod (T - v) over the given complex values; recognise coefficients as Gaussian integers / p^e."""
    co = [mpc(1)]
    for v in vals:
        new = [mpc(0)] * (len(co) + 1)
        for k, c in enumerate(co):
            new[k + 1] += c
            new[k] -= v * c
        co = new
    tol = mpf(10) ** (-(mp.dps // 2))
    for e in range(0, 12):
        sc = mpf(p) ** e
        ints, ok = [], True
        for c in co:
            A, B = nint(c.real * sc), nint(c.imag * sc)
            if abs(c.real * sc - A) > tol or abs(c.imag * sc - B) > tol:
                ok = False
                break
            ints.append((int(A), int(B)))
        if ok:
            return ints, e
    return None, None


def run(p, dps):
    setup(dps)
    selftest()
    a0, b0 = primary(p)
    rp = (-a0 * pow(b0, -1, p)) % p          # i mod pi
    assert (rp * rp + 1) % p == 0 and (a0 + b0 * rp) % p == 0
    inv2 = pow(2, -1, p)
    invr = pow(rp, -1, p)

    def beta(x, y):
        return ((x + y) * inv2 % p, (x - y) * inv2 * invr % p)

    def u_of(x, y):
        a, b = beta(x, y)
        return mpc(a, b) / p

    w = {}
    for x in range(p):
        for y in range(p):
            if (x, y) == (0, 0) or (x, y) in w:
                continue
            xx = X(u_of(x, y))
            val = (1 + I) * (xx * xx - 1) / (xx * xx + 1)
            for k in range(4):
                w[(x * pow(rp, k, p) % p, y * pow(-rp, k, p) % p)] = val
    # C1
    c1 = max(abs(conj(w[(x, y)]) + I * w[(y, x)]) for (x, y) in w)
    # C2 (sample)
    c2 = mpf(0)
    for (x, y) in list(w)[:: max(1, len(w) // 200)]:
        u = u_of(x, y)
        c2 = max(c2, abs(w[(x, y)] ** 2 + X((1 + I) * u) / X(2 * u)))
    n = next(t for t in range(2, p) if leg(t, p) == -1)
    sq = [t for t in range(1, p) if leg(t, p) == 1]
    pim1 = mpc(a0 - 1, b0)
    pibm1 = mpc(a0 - 1, -b0)
    Npm1 = ((a0 - 1) ** 2 + b0 * b0)
    assert Npm1 % 16 == 0 and (a0 - 1) % 4 == 0 and b0 % 4 == 0
    Npm1 //= 16

    def pieces(gx, gy):
        WH = sum(w[(gx * s % p, gy * t % p)] for s in sq for t in sq) / 4
        Wpi = sum(leg(x, p) * w[(gx * x % p, 0)] for x in range(1, p)) / 4
        Wpib = sum(leg(y, p) * w[(0, gy * y % p)] for y in range(1, p)) / 4
        V = pibm1 / 4 * Wpi + pim1 / 4 * Wpib
        W = WH - Npm1 * (1 + I) - V
        return WH, Wpi, Wpib, V, W

    conjs = [pieces(gx, gy) for gx, gy in ((1, 1), (n, 1), (1, n), (n, n))]
    WH, Wpi, Wpib, V, W = conjs[0]
    c4 = abs(conj(Wpi) + I * Wpib)
    S = 16 * W / ((1 + I) * sqrt(p))
    Sr = int(nint(S.real))
    c3err = max(abs(S.real - Sr), abs(S.imag))
    Sb = birch(p)
    delta_bc = 0 if is_x2_32y2(p) else 1
    delta_g = Npm1 % 2
    polWH, eWH = charpoly_exact([c[0] for c in conjs], p)
    polV, eV = charpoly_exact([c[3] for c in conjs], p)
    print('p=%d pi=%d%+di  delta(x^2+32y^2)=%d  N(pi-1)/16 odd=%d | C1 conj err %.1e | C2 wsq err %.1e | C4 err %.1e'
          % (p, a0, b0, delta_bc, delta_g, c1, c2, c4))
    print('   C3: S=16W/((1+i)sqrt p) = %d (err %.1e), Birch S_p = %s, |match|=%s, v2(S_p)=%s'
          % (Sr, c3err, Sb, abs(Sr) == abs(Sb[0]) and Sb[1] == 0, v2(Sb[0])))
    print('   C5: ord2 multiset over 4 conjugates: W_H %s (denominator p^%s) | V %s (p^%s)'
          % (newton(polWH) if polWH else 'unrecognised', eWH, newton(polV) if polV else 'unrecognised', eV),
          flush=True)
    ok = (c1 < 1e-15 and c2 < 1e-15 and c4 < 1e-15 and c3err < 1e-10 and abs(Sr) == abs(Sb[0])
          and Sb[1] == 0 and delta_bc == delta_g and ((v2(Sb[0]) == 4) == (delta_bc == 1)))
    return ok


def main():
    dps = int(os.environ.get('REVIEW_DPS', '50'))
    ps = [int(a) for a in sys.argv[1:]] or [17, 41, 73]
    allok = True
    for p in ps:
        assert p % 8 == 1
        allok &= run(p, dps)
    print('ALL OK' if allok else 'SOME CHECK FAILED')


if __name__ == '__main__':
    main()
