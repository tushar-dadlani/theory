"""The genus of x^2 + 2y^2 + 32z^2 (and of x^2 + 2y^2 + 8z^2): classes, automorphism counts,
representation numbers of primes p = 1 (mod 8), and the Siegel genus average.

Method (numerical, not a proof of genus membership):
  * enumerate reduced positive ternary forms with integral Gram matrix and the target determinant
    (a <= b <= c, |2t|, |2s| <= a, |2r| <= b, abc <= 2 det);
  * split into isometry classes by an explicit isometry search;
  * genus filter: equal determinant (odd places are then automatic, det is a power of 2) and equal
    2-adic value distribution of f(v) mod 2^(j+1) over v mod 2^j, j = 6  (a necessary condition,
    used as the genus test here);
  * Siegel: r_gen(n) = sum_i r_i(n)/|O_i| / sum_i 1/|O_i|.
Usage: python3 genus.py [NMAX]   (NMAX default 30000; prints a table for primes p = 1 (8) < 400)
"""
import sys
from itertools import product
from math import isqrt
from fractions import Fraction
from c3lib import primes_upto, classno_4N_mod8_1

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30000


def det3(G):
    (a, t, s), (_, b, r), (_, _, c) = G
    return a * (b * c - r * r) - t * (t * c - r * s) + s * (t * r - b * s)


def form(a, b, c, r, s, t):
    return ((a, t, s), (t, b, r), (s, r, c))


def val(G, v):
    return sum(G[i][j] * v[i] * v[j] for i in range(3) for j in range(3))


def bil(G, v, w):
    return sum(G[i][j] * v[i] * w[j] for i in range(3) for j in range(3))


def short_vectors(G, m):
    """all v with G(v) <= m (crude box bound via the diagonal of the inverse)."""
    d = det3(G)
    (a, t, s), (_, b, r), (_, _, c) = G
    adj = [b * c - r * r, a * c - s * s, a * b - t * t]
    bounds = [isqrt(m * adj[i] // d) + 1 for i in range(3)]
    out = []
    for v in product(*(range(-B, B + 1) for B in bounds)):
        q = val(G, v)
        if 0 < q <= m:
            out.append((q, v))
    return out


def isometries(G, H, count=False):
    """number (or existence) of integral v1, v2, v3 with Gram(v) = H w.r.t. G and det = +-1."""
    m = max(H[0][0], H[1][1], H[2][2])
    sv = short_vectors(G, m)
    by = {}
    for q, v in sv:
        by.setdefault(q, []).append(v)
    n = 0
    for v1 in by.get(H[0][0], []):
        for v2 in by.get(H[1][1], []):
            if bil(G, v1, v2) != H[0][1]:
                continue
            for v3 in by.get(H[2][2], []):
                if bil(G, v1, v3) != H[0][2] or bil(G, v2, v3) != H[1][2]:
                    continue
                M = (v1, v2, v3)
                dm = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                      - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                      + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
                if abs(dm) == 1:
                    n += 1
                    if not count:
                        return 1
    return n


def profile(G, j=6):
    mod = 1 << j
    cnt = [0] * (2 * mod)
    for v in product(range(mod), repeat=3):
        cnt[val(G, v) % (2 * mod)] += 1
    return tuple(cnt)


def reduced_forms(D):
    out = []
    a = 1
    while a ** 3 <= 2 * D:
        b = a
        while a * b * b <= 2 * D:
            c = b
            while a * b * c <= 2 * D:
                for t in range(-(a // 2), a // 2 + 1):
                    for s in range(-(a // 2), a // 2 + 1):
                        for r in range(-(b // 2), b // 2 + 1):
                            G = form(a, b, c, r, s, t)
                            if det3(G) != D:
                                continue
                            if a * b - t * t <= 0:
                                continue
                            out.append(G)
                c += 1
            b += 1
        a += 1
    return out


def theta(G, N):
    r = [0] * (N + 1)
    for q, v in short_vectors(G, N):
        r[q] += 1
    r[0] = 1
    return r


def genus_of(G0, label):
    D = det3(G0)
    P0 = profile(G0)
    cls = []
    for G in reduced_forms(D):
        if profile(G) != P0:
            continue
        if any(isometries(H, G) for H in cls):
            continue
        cls.append(G)
    print(f"\n== genus of {label} (det {D}): {len(cls)} classes")
    auts = [isometries(G, G, count=True) for G in cls]
    for G, o in zip(cls, auts):
        (a, t, s), (_, b, r), (_, _, c) = G
        print(f"   [{a},{b},{c}; 2r={2*r},2s={2*s},2t={2*t}]  |O| = {o}")
    return cls, auts


if __name__ == "__main__":
    NT = 400
    H = classno_4N_mod8_1(NMAX)
    for G0, label in [(form(1, 2, 32, 0, 0, 0), "x^2+2y^2+32z^2"), (form(1, 2, 8, 0, 0, 0), "x^2+2y^2+8z^2")]:
        cls, auts = genus_of(G0, label)
        th = [theta(G, NMAX) for G in cls]
        w = [Fraction(1, o) for o in auts]
        W = sum(w)
        print(f"   mass sum 1/|O| = {W}")
        ps = [p for p in primes_upto(NMAX) if p % 8 == 1]
        bad = 0
        for p in ps:
            gav = sum(wi * t[p] for wi, t in zip(w, th)) / W
            if p < NT:
                print(f"   p={p:4d} h={H[p]:3d} r_i(p)={[t[p] for t in th]}  genus avg={gav}  (avg/h = {gav / H[p]})")
            ratio = gav / H[p]
            if ratio != (2 if det3(G0) == 64 else 4):
                bad += 1
        print(f"   genus average = {'2h' if det3(G0) == 64 else '4h'} on primes p = 1 (8) < {NMAX}: failures {bad} / {len(ps)}")
