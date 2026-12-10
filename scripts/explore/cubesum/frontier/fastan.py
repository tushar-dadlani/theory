"""Fast Dirichlet coefficients and central L-values for E_p : x³ + y³ = p (all primes p ≠ 3 at once).

a_q(E_p) for a good prime q ≡ 1 (mod 3) is cslib.ap: −Tr(conj(χ)·π), π primary, χ = (4D/π)₆, D = −432p².
χ is the unit z with z ≡ (−1728p²)^{(q−1)/6} (mod π), so for each q we tabulate the six possible values once
(`prep`) and per curve need one `pow` mod q. a_q = 0 at q ≡ 2 (mod 3); a_{3^k} = a_{p^k} = 0 (additive
reduction), as in cert_gen.an_table (the generators' coefficients; checked in `selftest`).

Λ normalisation of the generators (Λ(s) = (√N/2π)^s Γ(s) L(s), X = √N/2π, N = 9p² for p ≡ 2, 7 mod 9, else 27p²):
    Λ(1)   = 2X Σ aₙ/n e^{−n/X}                   (ε = +1; = κ·T_p for p ≡ 1 mod 9, rvz_u_theta.md)
    Λ′(1)  = 2X Σ aₙ/n E₁(n/X)                     (ε = −1; = 2 I′(1) of deriv_plan.py)
    Λ″(1)  = 4X Σ aₙ/n G₂(n/X)                     (ε = +1, Λ(1) = 0; = 2 I″(1) of r2_plan.py)
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))
sys.path.insert(0, os.path.join(HERE, "..", "..", "cm"))
from cmfield import prime_element, primary_eis, mul, units, reduce_mod  # noqa: E402

EULER = 0.5772156649015329


def sieve_spf(M):
    spf = list(range(M + 1))
    for i in range(2, math.isqrt(M) + 1):
        if spf[i] == i:
            for j in range(i * i, M + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


class Tables:
    """Per-q tables for all q ≤ M (shared by every curve)."""

    def __init__(self, M):
        self.M = M
        self.spf = sieve_spf(M)
        self.primes = [q for q in range(2, M + 1) if self.spf[q] == q]
        self.tab = {}
        for q in self.primes:
            if q % 3 != 1:
                continue
            pi = primary_eis(prime_element(-3, q))
            t = {}
            for z in units(-3):
                x = mul(-3, (z[0], -z[1]), pi)
                t[reduce_mod(-3, z, pi, q)] = -x[0]
            self.tab[q] = t

    def ap(self, p, q):
        if q == 3 or q == p:
            return 0
        if q % 3 == 2:
            return 0
        w = pow((-1728 * p * p) % q, (q - 1) // 6, q)
        return self.tab[q][w]

    def an(self, p, M=None):
        """[a_0, …, a_M] of E_p (a_0 = 0)."""
        M = M or self.M
        assert M <= self.M
        spf = self.spf
        a = [0] * (M + 1)
        a[1] = 1
        # prime powers first
        for q in self.primes:
            if q > M:
                break
            A = self.ap(p, q)
            good = 0 if q in (3, p) else 1
            prev2, prev1 = 1, A
            a[q] = A
            qk = q * q
            while qk <= M:
                cur = A * prev1 - good * q * prev2
                a[qk] = cur
                prev2, prev1 = prev1, cur
                qk *= q
        for n in range(2, M + 1):
            q = spf[n]
            if q == n:
                continue
            m, pk = n, 1
            while m % q == 0:
                m //= q
                pk *= q
            if m == 1:
                continue
            a[n] = a[pk] * a[m]
        return a


# ---------------------------------------------------------------- special functions

def _laguerre(n):
    """Gauss–Laguerre nodes/weights (Numerical Recipes gaulag, alpha = 0)."""
    xs, ws = [], []
    z = 0.0
    for i in range(n):
        if i == 0:
            z = 3.0 / (1.0 + 2.4 * n)
        elif i == 1:
            z += 15.0 / (1.0 + 2.5 * n)
        else:
            ai = i - 1
            z += ((1.0 + 2.55 * ai) / (1.9 * ai)) * (z - xs[i - 2])
        for _ in range(100):
            p1, p2 = 1.0, 0.0
            for j in range(n):
                p3 = p2
                p2 = p1
                p1 = ((2 * j + 1 - z) * p2 - j * p3) / (j + 1)
            pp = n * (p1 - p2) / z
            z1 = z
            z = z1 - p1 / pp
            if abs(z - z1) <= 1e-15 * abs(z):
                break
        xs.append(z)
        ws.append(-1.0 / (pp * n * p2))
    return xs, ws


LX, LW = _laguerre(48)


def E1(x):
    if x < 4:
        s, t = 0.0, 1.0
        for k in range(1, 80):
            t *= -x / k
            s -= t / k
        return -EULER - math.log(x) + s
    return math.exp(-x) / x * sum(w / (1 + s / x) for s, w in zip(LX, LW))


def G2(x):
    """∫_0^∞ u e^{−x eᵘ} du."""
    if x < 4:
        L = math.log(x)
        s = L * L / 2 + EULER * L + EULER ** 2 / 2 + math.pi ** 2 / 12
        t = 1.0
        for n in range(1, 120):
            t *= -x / n
            s += t / (n * n)
        return s
    return math.exp(-x) / x * sum(w * math.log1p(s / x) / (1 + s / x) for s, w in zip(LX, LW))


# ---------------------------------------------------------------- curve data

def conductor(p):
    return 9 * p * p if p % 9 in (2, 7) else 27 * p * p


def root_number(p):
    return 1 if p % 9 in (1, 2, 5) else -1


def scaleX(p):
    return math.sqrt(conductor(p)) / (2 * math.pi)


def lam_values(p, a, cut=42.0):
    """(Λ(1), Λ′(1), Λ″(1), Σ|aₙ|/n e^{−n/X}·2X) by the series above (Λ′ only meaningful for ε = −1, Λ, Λ″ for ε = +1)."""
    X = scaleX(p)
    nmax = min(len(a) - 1, int(cut * X) + 1)
    s0 = s1 = s2 = sab = 0.0
    for n in range(1, nmax + 1):
        c = a[n]
        if c == 0:
            continue
        x = n / X
        cn = c / n
        e = math.exp(-x)
        s0 += cn * e
        sab += abs(cn) * e
        if p % 9 in (4, 7, 8):
            s1 += cn * E1(x)
        elif p % 9 == 1:
            s2 += cn * G2(x)
    return 2 * X * s0, 2 * X * s1, 4 * X * s2, 2 * X * sab


def selftest():
    sys.path.insert(0, os.path.join(HERE, ".."))
    from cert_gen import an_table
    from deriv_plan import E1 as E1ref

    def G2ref(x, K=200000):
        U = max(3.0, math.log(60 / x))
        # fine Simpson (r2_plan.G2 uses a coarse grid and is off by ~1e-8 relative for x >= 5)
        h = U / K
        s = 0.0
        for i in range(K + 1):
            u = i * h
            s += (1 if i in (0, K) else (4 if i % 2 else 2)) * u * math.exp(-x * math.exp(u))
        return s * h / 3
    T = Tables(3000)
    for p in (5, 7, 11, 19, 23, 37, 73, 113, 433, 499):
        assert T.an(p, 3000) == an_table(p, 3000), p
    for x in (0.01, 0.5, 2, 3.9, 4.1, 7, 12, 30):
        assert abs(E1(x) - E1ref(x)) <= 1e-12 * E1ref(x), (x, E1(x), E1ref(x))
        assert abs(G2(x) - G2ref(x)) <= 1e-10 * G2ref(x), (x, G2(x), G2ref(x))
    print("selftest ok")


if __name__ == "__main__":
    selftest()
