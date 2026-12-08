"""A2 numerics: conductor / root number of x^3 + y^3 = p and the finite Gauss-sum identities behind the
Lean proof (BSDCubeFE*).

(1) conductor_root (numerical FE) for primes 5 <= p < PMAX, p != 3: N = 9p^2 (p = 2, 7 mod 9), 27p^2
    otherwise; eps = +1 for p = 1, 2, 5 mod 9, -1 for p = 4, 7, 8 mod 9.
(2) For inert p (p = 2 mod 3) the exact finite identities, in the repo's conventions
    (beta = x + y w, (z)_2 = w-coordinate, primary = 1 mod 3, uW k = (1 + w)^k):
      lam(beta)  = conj(chiI p (u beta)) * u,  u = uW (kP beta)          (the tabG unit)
      L(gamma)   = sum_{x,y < 3p} lam(x + y w) e((beta gamma)_2 / 3p)
    * kappa = 1 (p = 5, 8 mod 9):    L(gamma) = conj lam(gamma) L(1),  L(1) = 3 eps p;
    * kappa = 1 + 2w (p = 2 mod 9):  L(gamma) = 0 unless kappa | gamma,
                                     L(kappa gamma') = conj lam(gamma') L(kappa), L(kappa) = 3 eps p kappa;
    * the p-part S(gamma) = sum_{beta mod p} conj chiI(beta) e((beta gamma)_2/p) = p chiI(gamma);
    * the unit-averaged table transform: sum_{N gamma = k} T^(gamma) gamma_2 = -L(1) c(k)/sqrt(-3)
      (kappa = 1), = L(kappa) c(k/3) (kappa = 1 + 2w), c(k) = sum_{alpha primary} Tr psi(alpha).

Run: python3 -I cube_fe.py [PMAX]
"""
import cmath
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from cslib import conductor_root  # noqa: E402

W = complex(-0.5, 3 ** 0.5 / 2)


def mul(a, b):
    (x, y), (u, v) = a, b
    return (x * u - y * v, x * v + y * u - y * v)


def cj(a):
    return (a[0] - a[1], -a[1])


def nw(a):
    return a[0] ** 2 - a[0] * a[1] + a[1] ** 2


UW = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]


def kP(z):
    for k in range(6):
        u = mul(UW[k], z)
        if u[0] % 3 == 1 and u[1] % 3 == 0:
            return k
    return 6


def powmod(z, e, p):
    r = (1, 0)
    while e:
        if e & 1:
            r = mul(r, z)
            r = (r[0] % p, r[1] % p)
        z = mul(z, z)
        z = (z[0] % p, z[1] % p)
        e >>= 1
    return r


def chiI(p, z):
    """index in {0, 2, 4} (uW) or None for p | z."""
    n = nw(z) % p
    if n == 0:
        return None
    b = mul(powmod(z, (p + 1) // 3, p), (pow(n, (p - 2) // 3, p), 0))
    b = (b[0] % p, b[1] % p)
    for k in (0, 2, 4):
        if (b[0] - UW[k][0]) % p == 0 and (b[1] - UW[k][1]) % p == 0:
            return k
    raise ValueError


def toC(z):
    return z[0] + z[1] * W


def lam(p, z):
    k = kP(z)
    if k == 6:
        return 0
    u = UW[k]
    c = chiI(p, mul(u, z))
    if c is None:
        return 0
    return toC(mul(cj(UW[c]), u))


def tab(p, z):
    return 1 if lam(p, z) == 1 else 0


def e(x):
    return cmath.exp(2j * cmath.pi * x)


def Lsum(p, g, f):
    m = 3 * p
    s = 0
    for x in range(m):
        for y in range(m):
            v = f(p, (x, y))
            if v:
                s += v * e(mul((x, y), g)[1] / m)
    return s


def ctheta(p, k):
    """c(k) = sum_{alpha primary, N alpha = k} Tr psi(alpha), psi = conj chi * alpha, chi = chiI p."""
    s = 0
    R = int(2 * k ** 0.5) + 2
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x % 3 == 1 and y % 3 == 0 and nw((x, y)) == k:
                c = chiI(p, (x, y))
                if c is None:
                    continue
                ps = mul(cj(UW[c]), (x, y))
                s += 2 * ps[0] - ps[1]
    return s


def check_gauss(p):
    kap = (1, 2) if p % 9 == 2 else (1, 0)
    Lk = Lsum(p, kap, lam)
    eps = Lk / (3 * p * toC(kap))
    ok = abs(eps.imag) < 1e-9 and abs(abs(eps.real) - 1) < 1e-9
    eps = round(eps.real)
    bad = 0
    for g1 in range(-4, 5):
        for g2 in range(-4, 5):
            g = (g1, g2)
            Lg = Lsum(p, g, lam)
            if kap == (1, 0):
                pred = lam(p, g).conjugate() * Lk if lam(p, g) != 0 else 0
            else:
                # kappa | gamma  <=>  3 | Tr gamma = 2 g1 - g2
                if (2 * g1 - g2) % 3:
                    pred = 0
                else:
                    # gamma' = gamma / kappa: kappa * (a + b w) = (a - 2b) + (2a - b) w
                    a = (2 * g2 - g1) // 3  # solve a - 2b = g1, 2a - b = g2
                    b = (g2 - 2 * g1) // 3
                    assert mul(kap, (a, b)) == g, (g, a, b)
                    lg = lam(p, (a, b))
                    pred = lg.conjugate() * Lk if lg != 0 else 0
            if abs(Lg - pred) > 1e-6:
                bad += 1
    # p-part
    badS = 0
    for g in [(1, 0), (2, 3), (0, 1), (p, 0), (4, -1)]:
        S = 0
        for x in range(p):
            for y in range(p):
                c = chiI(p, (x, y))
                if c is not None:
                    S += toC(cj(UW[c])) * e(mul((x, y), g)[1] / p)
        cg = chiI(p, g)
        pred = 0 if cg is None else p * toC(UW[cg])
        if abs(S - pred) > 1e-6:
            badS += 1
    # unit-averaged table transform vs c(k)
    badT = 0
    for k in range(1, 40):
        tot = 0
        R = int(2 * k ** 0.5) + 2
        for g1 in range(-R, R + 1):
            for g2 in range(-R, R + 1):
                if nw((g1, g2)) == k:
                    tot += Lsum(p, (g1, g2), tab) * g2
        if kap == (1, 0):
            pred = -Lk * ctheta(p, k) / (3 ** 0.5 * 1j)
        else:
            pred = Lk * (ctheta(p, k // 3) if k % 3 == 0 else 0)
        if abs(tot - pred) > 1e-6:
            badT += 1
    return eps, ok, bad, badS, badT


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 110
    from cslib import primes_upto  # noqa: E402
    if PMAX > 0:
        print("(1) numerical FE: p, p mod 9, conductor, eps")
        for p in primes_upto(PMAX):
            if p in (2, 3):
                continue
            C, eps, d, _ = conductor_root(p)
            pred_C = 9 * p * p if p % 9 in (2, 7) else 27 * p * p
            pred_e = 1 if p % 9 in (1, 2, 5) else -1
            flag = "" if (C == pred_C and eps == pred_e) else "  MISMATCH"
            print(f"  p={p:4d} ({p % 9})  N={C}  eps={eps:+d}  defect={d:.1e}{flag}")
    print("(2) Gauss-sum identities, inert p: p, p mod 9, eps(L), L ok, #bad L(gamma), #bad S, #bad table")
    for p in [5, 11, 17, 29, 47]:
        print(" ", p, p % 9, check_gauss(p))
