"""Rank-1 cube sums x³ + y³ = p, p ≡ 4, 7, 8 (mod 9), 100 < p ≤ 500: a point of class ξ by a search on the
3-cover Y + 12p√−3 = ξ γ³ (the descent cover of BridgeBSDCubeR1Img / R1SplitImg).

ξ = ω^{a0} π π̄² (split, split_img.consts) or ξ = ω, ω² (inert).  With γ = (U + Vω)/W and ξ (U + Vω)³ = P + Qω
in ℤ[ω]: the √−3-coordinate gives Q/(24p) = W³, then Y = 12p (2P − Q)/Q, X = N(ξ)^{1/3} N(γ).
Only U ≡ ρV (mod p) with ρ a root of Q(·, 1) mod p can work (p | Q), which makes boxes |U|, |V| ≤ B cheap.

Output (points_r1x.out, one line per p): p, the class, S = (X, Y), γ = (re, im) in the basis (1, √−3), and a
multiple kS with odd X-numerator (for rank_ge_one_of).

Run: python3 -I points_r1x.py [B]
"""
import os
import sys
from fractions import Fraction as F
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent_r1 import add  # noqa: E402
from split_img import consts, kpow, km, iota, OM  # noqa: E402


def isp(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


PRIMES = [p for p in range(101, 501) if isp(p) and p % 9 in (4, 7, 8)]


def zmul(x, y):  # ℤ[ω]: (a + bω)(c + dω), ω² = −1 − ω
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def zpow(x, n):
    t = (1, 0)
    for _ in range(n):
        t = zmul(t, x)
    return t


def icbrt(n):
    if n < 0:
        r = icbrt(-n)
        return -r if r is not None else None
    if n < 2:
        return n
    x = int(round(n ** (1 / 3))) if n < 10 ** 45 else 1 << ((n.bit_length() + 2) // 3)
    for _ in range(300):
        y = (2 * x + n // (x * x)) // 3
        if abs(y - x) <= 1:
            x = y
            break
        x = y
    for c in (x - 2, x - 1, x, x + 1, x + 2):
        if c >= 0 and c ** 3 == n:
            return c
    return None


def cover_coeffs(xi):
    """Q(U, V) = Σ q_i U^(3−i) V^i and P likewise, for ξ (U + Vω)³."""
    # (U + Vω)³ = U³ (1) + 3U²V (ω) + 3UV² (ω²) + V³ (ω³ = 1)
    basis = [(1, 0), (0, 1), (-1, -1), (1, 0)]
    mult = [1, 3, 3, 1]
    Pc, Qc = [], []
    for e, m in zip(basis, mult):
        t = zmul(xi, e)
        Pc.append(m * t[0])
        Qc.append(m * t[1])
    return Pc, Qc


def form(c, U, V):
    return c[0] * U ** 3 + c[1] * U * U * V + c[2] * U * V * V + c[3] * V ** 3


def search(p, xi, B, normcube):
    Pc, Qc = cover_coeffs(xi)
    roots = [r for r in range(p) if form(Qc, r, 1) % p == 0]
    best = None
    for V in range(0, B + 1):
        cand = []
        if V % p == 0:
            if form(Qc, 1, 0) % p == 0:
                cand = range(-B, B + 1)
            else:
                cand = [U for U in range(-B, B + 1) if U % p == 0]
        else:
            for r in roots:
                u0 = (r * V) % p
                cand.extend(range(u0 - p * ((u0 + B) // p), B + 1, p))
        for U in cand:
            if (U == 0 and V == 0) or gcd(U, V) != 1 or (V == 0 and U < 0):
                continue
            Q = form(Qc, U, V)
            if Q == 0:
                continue
            t = F(Q, 24 * p)
            wn, wd = icbrt(t.numerator), icbrt(t.denominator)
            if wn is None or wd is None:
                continue
            P = form(Pc, U, V)
            Y = F(12 * p * (2 * P - Q), Q)
            W = F(wn, wd)
            g = iota(U, V)
            g = (g[0] / W, g[1] / W)
            X = normcube * (g[0] ** 2 + 3 * g[1] ** 2)
            if Y * Y != X ** 3 - 432 * p * p:
                continue
            h = max(abs(X.numerator), X.denominator)
            if best is None or h < best[0]:
                best = (h, X, Y, g)
        if best is not None and V > 2 * int(round(abs(best[0]) ** (1 / 3))) + 50:
            break
    return best


def lowpt(p, S):
    Q, k = S, 1
    D = -432 * p * p
    while Q[0].numerator % 2 == 0:
        Q, k = add(Q, S, D), k + 1
        if k > 12:
            return None
    return k, Q


def run(p, B):
    if p % 3 == 1:
        c = consts(p)
        xiz = zmul(zpow((0, 1), c["a0"]), zmul((c["a"], c["b"]), zpow((c["a"] - c["b"], -c["b"]), 2)))
        res = search(p, xiz, B, p)
        cls = ("split", c["a"], c["b"], c["r"], c["a0"])
        xiK = c["xi"]
    else:
        res, cls, xiK = None, None, None
        for k in (1, 2):
            r = search(p, zpow((0, 1), k), B, 1)
            if r is not None and (res is None or r[0] < res[0]):
                res, cls, xiK = r, ("inert", k), kpow(OM, k)
    if res is None:
        return None
    _, X, Y, g = res
    # check κ = ξ γ³
    assert (Y, F(12 * p)) == km(xiK, kpow(g, 3))
    lp = lowpt(p, (X, Y))
    return cls, (X, Y), g, lp


def main():
    B = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    ps = [int(a) for a in sys.argv[2:]] or PRIMES
    for p in ps:
        r = run(p, B)
        if r is None:
            print(f"p={p} NONE (B={B})", flush=True)
            continue
        cls, S, g, lp = r
        print(f"p={p} cls={cls} S=({S[0]},{S[1]}) gamma=({g[0]},{g[1]}) low={lp[0] if lp else None} "
              f"lowX={lp[1][0] if lp else None} lowY={lp[1][1] if lp else None}", flush=True)


if __name__ == "__main__":
    main()
