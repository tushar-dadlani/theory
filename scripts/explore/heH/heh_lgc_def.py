r"""The analytic content of heH, checked against the Lean *definitions* (not against the closed form).

    python3 -I heh_lgc_def.py            (about 1 minute)

(1) L1:  LgC(P, r, s) = (1/M) conj(Hs((r + s i)/M))          [M = P + 1, (r, s) != (0, 0) mod M]
    where the left side is the Lean definition (CxClassLimit7.LgC)
        LgC = Cls1(r,s; y=1) + (-i/M) sum_{k,l<M} e((kr+ls)/M) Cls1(k,l; Y=1/M^2),
        Cls1(r,s; y) = sum_{alpha = (r,s) mod M, alpha != 0} e^{-pi|alpha|^2 y}/conj(alpha),
    computed by brute-force lattice sums (G(k,l) = Cls1(k,l; 1/M^2) once, then a finite Fourier sum),
    and the right side uses the theta form of Hs.
      (a) double precision (pure Python complex): all 2 p^2 classes used by eLab for p = 17, and the classes of
          40 random labels for p = 41;
      (b) mpmath at 40 digits: the classes of 3 labels for p = 17.
(2) L2 (the (1-i)-isogeny / distribution relation) at the closed-form level, 60 digits:
        LgG(4p-1, 2p, b1, b2) = (1+i) LgC(4p-1, (b1+b2) mod M, (b2-b1) mod M),
    equivalently Hs(z) + Hs(z + (1+i)/2) = (1-i) Hs((1-i) z), at all labels for p = 17, 41 and at random z;
    and at the definition level (double precision, brute force) for p = 17.
(3) Exact (rational) label identities, all labels, p = 17, 41, 73, 89, 97, both r:
        z2 + wpt'(v) = conj(beta_v)/g  with  wpt'(v) = ((b1 - b2 - p)/4 - i (b1 + b2 - p)/4)/p,  g = (2+2i)p,
        wpt'(v) = wpt(tau v) mod Z[i],
        wpt'(sigma v) = -i wpt'(v) mod Z[i],  wpt'(sigma^2 v) = -wpt'(v),  wpt'(sigma^3 v) = i wpt'(v)  mod Z[i],
        p wpt'(v) in Z[i] and = 0 mod p only at v = 0 (so C3-7's apOrbit applies).
"""
import sys
import os
import cmath
import math
import random
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from heh_common import (mp, mpc, mpf, I, conj, set_dps, Hth, roots_r, dlB, dlU, dlV, wpt, sigma, tau)
import mpmath


# ------------------------------------------------------------------ brute force, double precision

def G_table_float(M, digits=16):
    R = int(M * math.sqrt(digits * math.log(10) / math.pi)) + 2
    E = {a: math.exp(-math.pi * a * a / (M * M)) for a in range(-R, R + 1)}
    G = [[0j] * M for _ in range(M)]
    for a in range(-R, R + 1):
        Ea = E[a]
        ka = a % M
        row = G[ka]
        for b in range(-R, R + 1):
            if a == 0 and b == 0:
                continue
            row[b % M] += Ea * E[b] / complex(a, -b)
    return G


def cls1_y1_float(M, r, s):
    tot = 0j
    for a in range(r - 3 * M, r + 3 * M + 1, M):
        for b in range(s - 3 * M, s + 3 * M + 1, M):
            if (a or b) and a * a + b * b < 200:
                tot += math.exp(-math.pi * (a * a + b * b)) / complex(a, -b)
    return tot


def LgC_def_float(M, r, s, G, ek):
    dual = 0j
    for k in range(M):
        ekr = ek[(k * r) % M]
        Gk = G[k]
        for l in range(M):
            dual += ekr * ek[(l * s) % M] * Gk[l]
    return cls1_y1_float(M, r, s) + (-1j / M) * dual


def Hth_float(z):
    v = Hth(mpc(z.real, z.imag))
    return complex(v)


def LgC_closed_float(M, r, s):
    return Hth_float(complex(r, s) / M).conjugate() / M


def classes_of(p, r, x, y):
    b1, b2 = dlB(p, r, x, y)
    M, d = 4 * p, 2 * p
    return [(b1 % M, b2 % M), ((b1 + d) % M, (b2 + d) % M)]


def part1a():
    set_dps(20)
    for p, nlab in ((17, None), (41, 40)):
        M = 4 * p
        r = roots_r(p)[0]
        t0 = time.time()
        G = G_table_float(M)
        ek = [cmath.exp(2j * math.pi * n / M) for n in range(M)]
        labs = [(x, y) for x in range(p) for y in range(p)]
        if nlab:
            random.seed(p)
            labs = [(0, 0)] + random.sample(labs[1:], nlab)
        cl = sorted({c for v in labs for c in classes_of(p, r, *v)})
        err = 0.0
        rel = 0.0
        for (a, b) in cl:
            L1 = LgC_def_float(M, a, b, G, ek)
            L2 = LgC_closed_float(M, a, b)
            err = max(err, abs(L1 - L2))
            rel = max(rel, abs(L1 - L2) / abs(L2))
        print(f"(1a) p = {p}, M = {M}: {len(cl)} classes, max |LgC_def - conj(Hs)/M| = {err:.2e} "
              f"(rel {rel:.2e}), {time.time() - t0:.0f}s")
        if p == 17:
            # (2) at the definition level: LgG(def) = (1+i) LgC(def) at the (1-i)-image class
            e2 = 0.0
            for (x, y) in labs:
                b1, b2 = dlB(p, r, x, y)
                lhs = sum(LgC_def_float(M, a, b, G, ek) for a, b in classes_of(p, r, x, y))
                rhs = (1 + 1j) * LgC_def_float(M, (b1 + b2) % M, (b2 - b1) % M, G, ek)
                e2 = max(e2, abs(lhs - rhs))
            print(f"(2-def) p = 17: all labels, max |LgG_def - (1+i) LgC_def((1-i)beta)| = {e2:.2e}")


# ------------------------------------------------------------------ brute force, mpmath 40 digits

def part1b():
    set_dps(45)
    p = 17
    M = 4 * p
    r = roots_r(p)[0]
    t0 = time.time()
    R = int(M * math.sqrt(42 * math.log(10) / math.pi)) + 2
    E = {a: mpmath.exp(-mpmath.pi * a * a / (M * M)) for a in range(0, R + 1)}
    G = {}
    for a in range(-R, R + 1):
        Ea = E[abs(a)]
        for b in range(-R, R + 1):
            if a == 0 and b == 0:
                continue
            if a * a + b * b > R * R:
                continue
            key = (a % M, b % M)
            G[key] = G.get(key, mpc(0)) + Ea * E[abs(b)] / mpc(a, -b)
    ek = [mpmath.expj(2 * mpmath.pi * n / M) for n in range(M)]
    worst = mpf(0)
    for v in [(0, 0), (1, 0), (3, 11)]:
        for (a, b) in classes_of(p, r, *v):
            c1 = mpc(0)
            for aa in range(a - 2 * M, a + 2 * M + 1, M):
                for bb in range(b - 2 * M, b + 2 * M + 1, M):
                    if (aa or bb) and aa * aa + bb * bb < 400:
                        c1 += mpmath.exp(-mpmath.pi * (aa * aa + bb * bb)) / mpc(aa, -bb)
            dual = mpc(0)
            for k in range(M):
                for l in range(M):
                    g = G.get((k, l))
                    if g is not None:
                        dual += ek[(k * a + l * b) % M] * g
            L1 = c1 + (-I / M) * dual
            L2 = conj(Hth(mpc(a, b) / M)) / M
            worst = max(worst, abs(L1 - L2))
    print(f"(1b) p = 17, 6 classes at 45 dps (lattice radius {R}): max |LgC_def - conj(Hs)/M| = "
          f"{mpmath.nstr(worst, 3)}, {time.time() - t0:.0f}s")


# ------------------------------------------------------------------ (2) closed form, 60 digits

def part2():
    set_dps(60)
    v0 = mpc(1, 1) / 2
    random.seed(7)
    e = mpf(0)
    for _ in range(5):
        z = mpc(random.uniform(-.5, .5), random.uniform(-.5, .5))
        e = max(e, abs(Hth(z) + Hth(z + v0) - (1 - I) * Hth((1 - I) * z)))
    print(f"(2) Hs(z) + Hs(z + (1+i)/2) = (1-i) Hs((1-i)z) at 5 random z, 60 dps: max err {mpmath.nstr(e, 3)}")
    for p in (17, 41):
        r = roots_r(p)[0]
        M = 4 * p
        e = mpf(0)
        for x in range(p):
            for y in range(p):
                b1, b2 = dlB(p, r, x, y)
                lhs = sum(conj(Hth(mpc(a, b) / M)) / M for a, b in classes_of(p, r, x, y))
                rhs = (1 + I) * conj(Hth(mpc((b1 + b2) % M, (b2 - b1) % M) / M)) / M
                e = max(e, abs(lhs - rhs))
        print(f"(2) p = {p}: all labels, LgG = (1+i) LgC((1-i) beta) via closed form, max err {mpmath.nstr(e, 3)}")


# ------------------------------------------------------------------ (3) exact label identities

def wpt_prime(p, r, x, y):
    b1, b2 = dlB(p, r, x, y)
    assert (b1 - b2 - p) % 4 == 0 and (b1 + b2 - p) % 4 == 0
    return (Fr(b1 - b2 - p, 4 * p), Fr(-(b1 + b2 - p), 4 * p))


def is_int(c):
    return c[0].denominator == 1 and c[1].denominator == 1


def part3():
    for p in (17, 41, 73, 89, 97):
        for r in roots_r(p):
            bad = 0
            for x in range(p):
                for y in range(p):
                    b1, b2 = dlB(p, r, x, y)
                    w = wpt_prime(p, r, x, y)
                    # z2 + w' = conj(beta)/g exactly: conj(beta)/g = (b1 - b2 i)(2 - 2i)/(8p)
                    g_re = Fr(2 * b1 - 2 * b2, 8 * p)
                    g_im = Fr(-2 * b1 - 2 * b2, 8 * p)
                    ok = (Fr(1, 4) + w[0] == g_re) and (Fr(-1, 4) + w[1] == g_im)
                    # w' = wpt(tau v) mod Z[i]
                    tx, ty = tau(p, r, x, y)
                    wt = (Fr(dlU(p, tx, ty), p), Fr(dlV(p, r, tx, ty), p))
                    ok &= is_int((w[0] - wt[0], w[1] - wt[1]))
                    # rotation laws
                    for j, (cr, ci) in ((1, (0, -1)), (2, (-1, 0)), (3, (0, 1))):
                        ws = wpt_prime(p, r, *sigma(p, r, x, y, j))
                        rot = (cr * w[0] - ci * w[1], cr * w[1] + ci * w[0])   # (cr + ci i) w
                        ok &= is_int((ws[0] - rot[0], ws[1] - rot[1]))
                    # p w' integral, nonzero mod p off v = 0
                    pw = (w[0] * p, w[1] * p)
                    ok &= is_int(pw)
                    if (x, y) != (0, 0):
                        ok &= not (pw[0].numerator % p == 0 and pw[1].numerator % p == 0)
                    bad += (not ok)
            print(f"(3) p = {p}, r = {r}: exact label identities fail at {bad} of {p * p} labels")


if __name__ == "__main__":
    part3()
    part2()
    part1a()
    part1b()
