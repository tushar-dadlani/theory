"""The image bound for x³ + y³ = p, p ≡ 4, 7 (mod 9) (split in ℤ[ω]): data and checks for
lean/TDLean/Audit/BridgeBSDCubeR1Split*.lean.

Notation (as in Audit/BridgeBSDCubeR1Img): a point (X, Y) of Ecs p : Y² = X³ − 432p² gives a coprime
solution x³ + y³ = p s³ with (x : y : s) = (36p + Y : 36p − Y : 6X), α = x + yω, and
κ(Y) = Y + 12p√−3 = (2X/s) α (1 − ω²).  p = ππ̄, π = a + bω; r ∈ ℤ with r² + r + 1 ≡ 0 and a + br ≡ 0
(mod p), so φ₁ : ℤ[ω] → F_p, ω ↦ r, kills π, and φ₂ : ω ↦ r² kills π̄.  χ(u) = u^((p−1)/3), ζ = χ(r).

Global (unique factorisation): α = (1 − ω)^g ωʲ ρ δ³, g = [3 | x + y], ρ = 1 if p | x + y, ρ = π if
p | x + ry, ρ = π̄ if p | x + r²y; if ρ ≠ 1 then 3^g (x + y) is a cube.
Local (χ of φ₁, φ₂):  ρ = 1: j ≡ g − 1;  ρ = π: j ≡ 2 + g + t;  ρ = π̄: j ≡ 2 + g − t,  χ(a + br²) = ζ^t.
Hence κ(Y) ∈ ⟨ξ⟩ K^×³ with ξ = ω^{a0} π π̄², a0 ≡ −t (mod 3)  (the single condition ζ^{a0} χ(a + br²) = 1).

Checks: (1) the constants; (2) κ(Y_S) = ξ γ³ for the point S of descent_r1.PTS (γ printed for Lean);
(3) the case analysis on the points nS, n = 1..6 (g, ρ, j recomputed from the factorisation).

Run: python3 -I split_img.py
"""
import math
import os
import sys
from fractions import Fraction as F
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent_r1 import PTS, add, W  # noqa: E402

SPLIT = [7, 13, 31, 43, 61, 67, 79, 97]


# K = Q(√−3), elements (re, im) = re + im √−3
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


def iota(a, b):  # a + bω
    return (F(a) - F(b, 2), F(b, 2))


OM = iota(0, 1)


def kcbrt(t):
    """A rational cube root of t in K, or None (exact: Newton in high precision, rounding in ℤ[ω])."""
    from decimal import Decimal, getcontext
    import cmath
    if t == (0, 0):
        return (F(0), F(0))
    L = 1
    for q in t:
        L = L * q.denominator // gcd(L, q.denominator)
    L *= 2
    # e = L³ t ∈ ℤ[ω]: A + B√−3 = (A + B) + 2B ω
    A, B = t[0] * L ** 3, t[1] * L ** 3
    n1, n2 = A + B, 2 * B
    assert n1.denominator == 1 and n2.denominator == 1
    getcontext().prec = 120 + 3 * len(str(abs(n1.numerator) + abs(n2.numerator)))
    s3 = Decimal(3).sqrt()
    er, ei = Decimal(int(A * 1)) if False else Decimal(n1.numerator) - Decimal(n2.numerator) / 2, \
        Decimal(n2.numerator) * s3 / 2
    nrm = (er * er + ei * ei).sqrt()
    mag = (nrm.ln() / 3).exp()
    ph = cmath.phase(complex(float(er / nrm), float(ei / nrm)))
    for j in range(3):
        g0 = cmath.rect(1.0, (ph + 2 * cmath.pi * j) / 3)
        zr, zi = mag * Decimal(g0.real), mag * Decimal(g0.imag)
        for _ in range(400):
            # z³ − e, 3z²
            z2r, z2i = zr * zr - zi * zi, 2 * zr * zi
            z3r, z3i = z2r * zr - z2i * zi, z2r * zi + z2i * zr
            fr, fi = z3r - er, z3i - ei
            dr, di = 3 * z2r, 3 * z2i
            den = dr * dr + di * di
            qr, qi = (fr * dr + fi * di) / den, (fi * dr - fr * di) / den
            zr, zi = zr - qr, zi - qi
            if abs(qr) + abs(qi) < Decimal(10) ** (-20):
                break
        v = (2 * zi / s3).to_integral_value()
        u = (zr + v / 2).to_integral_value()
        gam = iota(int(u), int(v))
        gam = (gam[0] / L, gam[1] / L)
        if kpow(gam, 3) == t:
            return gam
    return None


def consts(p):
    m = (p - 1) // 3
    a, b = next((a, b) for a in range(1, p) for b in range(-p, p) if a * a - a * b + b * b == p)
    r = next(r for r in range(p) if (r * r + r + 1) % p == 0 and (a + b * r) % p == 0)
    zeta = pow(r, m, p)
    w2 = pow((a + b * r * r) % p, m, p)
    a0 = next(k for k in range(3) if pow(zeta, k, p) * w2 % p == 1)
    t = next(k for k in range(3) if pow(zeta, k, p) == w2)
    assert zeta != 1 and (a0 + t) % 3 == 0
    pi, pib = iota(a, b), iota(a - b, -b)
    xi = km(kpow(OM, a0), km(pi, km(pib, pib)))
    return dict(a=a, b=b, r=r, zeta=zeta, w2=w2, t=t, a0=a0, xi=xi, m=m)


def kap(p, Y):
    return (F(Y), F(12 * p))


def zw_div(al, de):
    """al / de in K."""
    return km(al, kinv(de))


def analyse(p, c, X, Y):
    """Case (g, rho, j) of a point and the predicted j."""
    u, v = (36 * p + Y) / (6 * X), (36 * p - Y) / (6 * X)
    s = F(1)
    # coprime model
    tq = u / v
    x, y = tq.numerator, tq.denominator
    sq = F(y) / v
    assert sq.denominator == 1
    s = sq.numerator
    assert x ** 3 + y ** 3 == p * s ** 3 and gcd(x, y) == 1
    a, b, r = c["a"], c["b"], c["r"]
    g = 1 if (x + y) % 3 == 0 else 0
    if (x + y) % p == 0:
        rho, rk = (F(1), F(0)), 1
    elif (x + r * y) % p == 0:
        rho, rk = iota(a, b), "pi"
    else:
        assert (x + r * r * y) % p == 0
        rho, rk = iota(a - b, -b), "pib"
    if rk != 1:
        cb = 3 ** g * (x + y)
        n = abs(cb)
        cr = int(round(n ** (1 / 3))) if n < 10 ** 30 else 1 << ((n.bit_length() + 2) // 3)
        for _ in range(400):
            cr = (2 * cr + n // (cr * cr)) // 3 if cr > 0 else 0
        while cr ** 3 > n:
            cr -= 1
        while (cr + 1) ** 3 <= n:
            cr += 1
        cr *= (1 if cb > 0 else -1)
        assert cr ** 3 == cb, (p, x, y)
    al = iota(x, y)
    base = km(kpow(iota(1, -1), g), rho)
    js = [j for j in range(3) if kcbrt(zw_div(al, km(kpow(OM, j), base))) is not None]
    assert len(js) == 1, (p, x, y, js)
    j = js[0]
    t = c["t"]
    pred = {1: (g - 1) % 3, "pi": (2 + g + t) % 3, "pib": (2 + g - t) % 3}[rk]
    assert j == pred, (p, rk, g, j, pred)
    # the class of κ
    K = kap(p, Y)
    ks = [k for k in range(3) if kcbrt(zw_div(K, kpow(c["xi"], k))) is not None]
    assert len(ks) == 1
    return (g, rk, j, ks[0])


def main():
    for p in SPLIT:
        c = consts(p)
        x, y, z = PTS[p]
        S = W(p, F(x, z), F(y, z))
        gam = kcbrt(zw_div(kap(p, S[1]), c["xi"]))
        if gam is None:  # S has class ξ²: use −S
            S = (S[0], -S[1])
            gam = kcbrt(zw_div(kap(p, S[1]), c["xi"]))
        assert gam is not None
        cases = []
        Q = S
        for n in range(1, 7):
            cases.append(analyse(p, c, *Q))
            assert cases[-1][3] == n % 3
            Q = add(Q, S, -432 * p * p)
        print(f"p={p:3d} p%9={p % 9} pi=({c['a']},{c['b']}) r={c['r']} zeta={c['zeta']} chi(a+br^2)={c['w2']} "
              f"t={c['t']} a0={c['a0']} S=({S[0]},{S[1]}) gamma={gam} cases(g,rho,j,k)={cases}")


if __name__ == "__main__":
    main()
