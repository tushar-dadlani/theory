"""Shared library for the RVZ scoping study (docs/rvz_scoping.md).

Pure Python (floats for analytic quantities, exact integers for everything algebraic).

Notation (as in Rodriguez Villegas-Zagier, "Which primes are sums of two cubes?", CMS Conf. Proc. 15 (1995),
MPI preprint 95-61):
    K = Q(omega), O = Z[omega], omega = e^{2 pi i/3};  E_1 : x^3 + y^3 = 1 (27a1) has L(E_1, s) = L(psi, s),
    psi((alpha)) = alpha for alpha = 1 (mod 3).
    p = 1 (mod 3) prime, w0 a cube root of unity mod p (fixes pi = (p, omega - w0)),
    chi(u) = omega^j  with  w0^j = (u mod pi / u-bar mod pi)^{(p-1)/3}  (mod p)    [anticyclotomic, trivial on Z]
    L(E_p, s) = L(psi chi^{+-1}, s), conductor 27 p^2; Omega_p = Omega_1 / p^{1/3},
    Omega_1 = Gamma(1/3)^3 / (2 pi sqrt 3) = 1.76663875...

Contents
* E1star(z): the weight-one Eisenstein-Kronecker function of the hexagonal lattice O,
      E_1^*(z) = "sum_{w in O} 1/(z + w)" (Hecke-regularised) = zeta(z; O) - (2 pi/sqrt 3) conj(z),
  evaluated by the q-expansion of the Weierstrass zeta function.
* hecke_sum(p, sign): (1/3p) sum_{x in (O/p)^*} chi^{sign}(x)-bar E_1^*(x~/3p),  x~ = x (mod p), x~ = 1 (mod 3).
  This is L(psi chi^{sign}, 1) (Hecke's trick for the weight-one partial Eisenstein series; Damerell's formula).
* telescoped_E1star(z, N): N E_1^*(z) = -sum_{k=1}^{N-2} (1/2)(wp'(kz) - wp'(z))/(wp(kz) - wp(z)) for an N-torsion
  point z: the "algebraic" form (only wp, wp' at torsion points).
* rvz_a(nmax): the RVZ polynomials a_n(t) (exact integer coefficients); B_k = a_{3k}(0).
* L_central(N, p): L(E_N, 1) via ../cubesum/cslib (Cremona's series), N = p or p^2.
"""
import sys
import os
import cmath
from math import pi, sqrt, gamma, log, exp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "cubesum"))

OMEGA = complex(-0.5, sqrt(3) / 2)
OMEGA1 = gamma(1 / 3) ** 3 / (2 * pi * sqrt(3))      # real period of x^3 + y^3 = 1
ETA1 = 2 * pi / sqrt(3)                               # quasi-period eta(1) of O; eta(w) = ETA1 * conj(w)
Q = cmath.exp(2j * pi * OMEGA)                        # |q| = e^{-pi sqrt 3} = 0.0043


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


# ---------------------------------------------------------------- Eisenstein-Kronecker function

def _reduce(a, b):
    """z = a + b omega  ->  representative with a, b in [-1/2, 1/2)."""
    a -= round(a)
    b -= round(b)
    return a, b


def zeta_O(z, terms=14):
    """Weierstrass zeta of O = Z + Z omega, for z reduced (|Im z| <= sqrt3/4)."""
    s = ETA1 * z + pi / cmath.tan(pi * z)
    qn = 1.0
    for n in range(1, terms + 1):
        qn *= Q
        s += 4 * pi * qn / (1 - qn) * cmath.sin(2 * pi * n * z)
    return s


def E1star_ab(a, b):
    """E_1^*(a + b omega) for real a, b (the point is reduced first; E_1^* is O-periodic)."""
    a, b = _reduce(a, b)
    z = a + b * OMEGA
    return zeta_O(z) - ETA1 * z.conjugate()


def wp_O(z, terms=14):
    """Weierstrass wp of O at reduced z, via wp = -zeta'."""
    s = -ETA1 + (pi / cmath.sin(pi * z)) ** 2
    qn = 1.0
    for n in range(1, terms + 1):
        qn *= Q
        s -= 8 * pi * pi * n * qn / (1 - qn) * cmath.cos(2 * pi * n * z)
    return s


def wpd_O(z, terms=14):
    s = -2 * pi ** 3 * cmath.cos(pi * z) / cmath.sin(pi * z) ** 3
    qn = 1.0
    for n in range(1, terms + 1):
        qn *= Q
        s += 16 * pi ** 3 * n * n * qn / (1 - qn) * cmath.sin(2 * pi * n * z)
    return s


def _pt(a, b):
    a, b = _reduce(a, b)
    return a + b * OMEGA


def telescoped_E1star(a, b, N):
    """E_1^*(z), z = a + b omega an N-torsion point, from wp and wp' only:
    N E_1^*(z) = -sum_{k=1}^{N-2} (wp'(kz) - wp'(z)) / (2 (wp(kz) - wp(z))),  k = 1 term read as 3 wp^2/wp'.
    (Telescoping zeta((k+1)z) - zeta(kz) - zeta(z) and zeta(Nz-ish) = eta(Nz) = N (eta-linear part).)"""
    z = _pt(a, b)
    w1, d1 = wp_O(z), wpd_O(z)
    s = 3 * w1 * w1 / d1          # k = 1: zeta(2z) - 2 zeta(z) = wp''/(2 wp') = 3 wp^2 / wp'  (g2(O) = 0)
    for k in range(2, N - 1):
        zk = _pt(k * a, k * b)
        s += (wpd_O(zk) - d1) / (2 * (wp_O(zk) - w1))
    return -s / N


# ---------------------------------------------------------------- the cubic character

def cube_root_unity(p):
    for w in range(2, p):
        if (w * w + w + 1) % p == 0:
            return w
    raise ValueError(p)


def chi_table(p):
    """chi on (O/p)^*, as a dict (a, b) -> j (chi = omega^j), with u = a + b omega."""
    w0 = cube_root_unity(p)
    pw = {pow(w0, j, p): j for j in range(3)}
    n = (p - 1) // 3
    tab = {}
    for a in range(p):
        for b in range(p):
            u1 = (a + b * w0) % p              # u mod pi
            u2 = (a + b * w0 * w0) % p         # u-bar mod pi  (= u mod pi-bar)
            if u1 == 0 or u2 == 0:
                continue
            r = u1 * pow(u2, p - 2, p) % p
            tab[(a, b)] = pw[pow(r, n, p)]
    return tab


def hecke_sum(p, sign=1, chi=None):
    """(1/3p) sum_x conj(chi(x))^sign E_1^*(x~ / 3p): returns the complex value.
    x~ = CRT lift: x~ = x (mod p), x~ = 1 (mod 3) coordinatewise (a~ = 1 mod 3, b~ = 0 mod 3)."""
    if chi is None:
        chi = chi_table(p)
    inv3 = pow(3, p - 2, p)
    om = [1, OMEGA, OMEGA.conjugate()]
    re, im = [], []
    for (a, b), j in chi.items():
        # x~ = 1 + 3 y with y = (x - 1)/3 mod p ; x~/(3p) = 1/(3p) + y/p
        ya = (a - 1) * inv3 % p
        yb = b * inv3 % p
        val = E1star_ab(1 / (3 * p) + ya / p, yb / p)
        c = om[(-sign * j) % 3]
        t = c * val
        re.append(t.real)
        im.append(t.imag)
    from math import fsum
    return complex(fsum(re), fsum(im)) / (3 * p)


# ---------------------------------------------------------------- RVZ recursions

def rvz_a(nmax):
    """a_0 = 1, a_{n+1} = -(1 - 8t^3) a_n' - (16n + 3) t^2 a_n - 4n(2n - 1) t a_{n-1}  (RVZ Theorem 3);
    a_1 = -3t^2.  Returns the list of coefficient lists (exact integers).  B_k = a_{3k}(0)."""
    a = [[1]]
    for n in range(nmax):
        cur = a[-1]
        d = [i * cur[i] for i in range(1, len(cur))] or [0]
        new = [0] * (len(cur) + 3)
        for i, c in enumerate(d):
            new[i] -= c
            new[i + 3] += 8 * c
        for i, c in enumerate(cur):
            new[i + 2] -= (16 * n + 3) * c
        if n > 0:
            for i, c in enumerate(a[-2]):
                new[i + 1] -= 4 * n * (2 * n - 1) * c
        a.append(new)
    return a


def rvz_a0_mod(nmax, p):
    """a_nmax(0) mod p (same recursion, coefficients mod p; memory O(n))."""
    prev, cur = None, [1]
    for n in range(nmax):
        d = [(i * cur[i]) % p for i in range(1, len(cur))] or [0]
        new = [0] * (len(cur) + 3)
        for i, c in enumerate(d):
            new[i] -= c
            new[i + 3] += 8 * c
        for i, c in enumerate(cur):
            new[i + 2] -= (16 * n + 3) * c
        if n > 0:
            for i, c in enumerate(prev):
                new[i + 1] -= 4 * n * (2 * n - 1) * c
        prev, cur = cur, [c % p for c in new]
    return cur[0]


# ---------------------------------------------------------------- L-values from the Dirichlet series

def L_central(N, cond):
    """L(E_N, 1) by Cremona's series (cslib), conductor cond (root number +1 assumed)."""
    from cslib import an_list, Lderiv
    M = int(45 * sqrt(cond) / (2 * pi)) + 2
    an = an_list(N, M)
    L, _ = Lderiv(an, cond, 0)
    return L


# ---------------------------------------------------------------- ring-class (CM point) form

def r_A2(nmax):
    """r(n) = #{(m, k) : m^2 + mk + k^2 = n} = 6 sum_{d | n} (d/3), n <= nmax (r(0) = 1)."""
    r = [0] * (nmax + 1)
    for d in range(1, nmax + 1):
        c = (0, 1, -1)[d % 3]
        if c:
            for n in range(d, nmax + 1, d):
                r[n] += 6 * c
    r[0] = 1
    return r


_RCACHE = {}


def Theta(tau):
    """Theta(tau) = sum_{m,k in Z} e^{2 pi i tau (m^2 + mk + k^2)} = (sqrt3/pi) E_1^*(1/3; Z + Z tau)."""
    y = tau.imag
    nmax = int(40 / (2 * pi * y)) + 2
    key = nmax
    if key not in _RCACHE:
        _RCACHE.clear()
        _RCACHE[key] = r_A2(nmax)
    r = _RCACHE[key]
    qq = cmath.exp(2j * pi * tau)
    s, qn = 0j, 1 + 0j
    for n in range(nmax + 1):
        if r[n]:
            s += r[n] * qn
        qn *= qq
    return s


def ring_class_sum(p, chi=None):
    """(pi/(3 sqrt3 p)) [ p Theta(p omega) + sum_k chi(omega - k) Theta((omega - k)/p) ]  (p - 1 CM points of
    discriminant -3p^2).  Should equal L(E_p, 1)."""
    if chi is None:
        chi = chi_table(p)
    om = [1, OMEGA, OMEGA.conjugate()]
    s = p * Theta(p * OMEGA)
    for k in range(p):
        key = ((-k) % p, 1)
        if key not in chi:
            continue
        s += om[chi[key]] * Theta((OMEGA - k) / p)
    return pi / (3 * sqrt(3) * p) * s


# ---------------------------------------------------------------- torsion form (algebraic)

def torsion_sum_complex(p, chi=None):
    """T_p = sum_{x in (O/p)^*} chi(x) / (X(x/p) - 12),  X = x-coordinate on Y^2 = X^3 - 432 of the point
    Omega_1 x / p:  X = 4 wp_O(x/p)/Omega_1^2, Y = 4 wpd_O(x/p)/Omega_1^3 (Omega_1 O is the lattice of
    y^2 = 4x^3 - 27, i.e. wp_O(1/3) = 3 Omega_1^2, wpd_O(1/3) = -9 Omega_1^3).  Claim: S_p = 2 T_p / (3 p^{2/3})."""
    if chi is None:
        chi = chi_table(p)
    om = [1, OMEGA, OMEGA.conjugate()]
    from math import fsum
    re, im = [], []
    for (a, b), j in chi.items():
        X = 4 * wp_O(_pt(a / p, b / p)) / OMEGA1 ** 2
        t = om[j] / (X - 12)
        re.append(t.real)
        im.append(t.imag)
    return complex(fsum(re), fsum(im))


def eds_at_3torsion(nmax):
    """W_n = psi_n(P), P = (12, -36) on Y^2 = X^3 - 432 (exact integers): division polynomials at the real
    3-torsion point.  For odd n, W_n = psi_n(12) (x-only)."""
    a, b = 0, -432
    X, Y = 12, -36
    W = [0, 1, 2 * Y, 3 * X ** 4 + 6 * a * X * X + 12 * b * X - a * a,
         4 * Y * (X ** 6 + 5 * a * X ** 4 + 20 * b * X ** 3 - 5 * a * a * X * X - 4 * a * b * X - 8 * b * b - a ** 3)]
    for n in range(5, nmax + 1):
        m = n // 2
        if n % 2:
            W.append(W[m + 2] * W[m] ** 3 - W[m - 1] * W[m + 1] ** 3)
        else:
            num = (W[m + 2] * W[m - 1] ** 2 - W[m - 2] * W[m + 1] ** 2) * W[m]
            assert num % W[2] == 0
            W.append(num // W[2])
    return W
