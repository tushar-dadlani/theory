"""Exact arithmetic in Z[i] and Z[omega] for the adelic-lite scoping study (docs/adelic_scoping.md).

Elements are pairs (a, b) = a + b*theta with theta = i (theta^2 = -1) or omega (theta^2 = -1 - theta).
These are the coordinates of the Lean files: `GaussianInt` (re, im) and `ZW` (re, im) with
`uW k = (1 + omega)^k`.

The additive pairing is <x, y> = (x y)_2, the theta-coordinate of x y. In both rings
(z)_2 = Tr(z / delta) with delta = 2i (Z[i]) or delta = sqrt(-3) = 1 + 2 omega (Z[omega]), a generator of
the different. So O is self-dual for <.,.>, and e(<x, y>/q) is the standard additive character of
O/q (the `dftW` convention of BSDCubeGauss1).

Pure Python, integers only (floats only in `toC`).
"""
import cmath
from math import isqrt

SQ3 = 3 ** 0.5


class Ring:
    def __init__(self, name):
        assert name in ("i", "w")
        self.name = name
        if name == "i":
            self.units = [(1, 0), (0, 1), (-1, 0), (0, -1)]          # i^k
            self.ram = 2                                              # the ramified rational prime
            self.varpi = (1, 1)                                       # 1 + i
            self.dK = -4
            self.theta_c = 1j
        else:
            self.units = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]   # uW k = (1 + omega)^k
            self.ram = 3
            self.varpi = (1, 2)                                       # 1 + 2 omega = sqrt(-3)
            self.dK = -3
            self.theta_c = complex(-0.5, SQ3 / 2)
        self.w = len(self.units)
        self._pe = {}

    # ------------------------------------------------------------ ring operations
    def mul(self, x, y):
        a, b = x
        c, d = y
        if self.name == "i":
            return (a * c - b * d, a * d + b * c)
        return (a * c - b * d, a * d + b * c - b * d)

    def conj(self, x):
        a, b = x
        return (a, -b) if self.name == "i" else (a - b, -b)

    def norm(self, x):
        a, b = x
        return a * a + b * b if self.name == "i" else a * a - a * b + b * b

    def add(self, x, y):
        return (x[0] + y[0], x[1] + y[1])

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1])

    def smul(self, k, x):
        return (k * x[0], k * x[1])

    def pow(self, x, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = self.mul(r, x)
            x = self.mul(x, x)
            e >>= 1
        return r

    def powmod(self, x, e, m):
        r = (1, 0)
        x = (x[0] % m, x[1] % m)
        while e:
            if e & 1:
                r = self.mul(r, x)
                r = (r[0] % m, r[1] % m)
            x = self.mul(x, x)
            x = (x[0] % m, x[1] % m)
            e >>= 1
        return r

    def divides(self, y, x):
        """y | x in O."""
        n = self.norm(y)
        z = self.mul(x, self.conj(y))
        return z[0] % n == 0 and z[1] % n == 0

    def div(self, x, y):
        """x / y, exact."""
        n = self.norm(y)
        z = self.mul(x, self.conj(y))
        assert z[0] % n == 0 and z[1] % n == 0, (x, y)
        return (z[0] // n, z[1] // n)

    def divround(self, x, y):
        n = self.norm(y)
        z = self.mul(x, self.conj(y))
        return ((2 * z[0] + n) // (2 * n), (2 * z[1] + n) // (2 * n))

    def gcd(self, x, y):
        while y != (0, 0):
            q = self.divround(x, y)
            x, y = y, self.sub(x, self.mul(q, y))
        return x

    def is_unit(self, x):
        return x in self.units

    def unit_index(self, x):
        return self.units.index(x)

    def red(self, x, q):
        """Coordinates reduced to [0, q)."""
        return (x[0] % q, x[1] % q)

    def sred(self, x, q):
        """Coordinates reduced to (-q/2, q/2]."""
        a, b = x[0] % q, x[1] % q
        if 2 * a > q:
            a -= q
        if 2 * b > q:
            b -= q
        return (a, b)

    def pair(self, x, y):
        """<x, y> = (x y)_2 = Tr(x y / delta)."""
        return self.mul(x, y)[1]

    def toC(self, x):
        return x[0] + x[1] * self.theta_c

    # ------------------------------------------------------------ primes
    def split_type(self, p):
        if p == self.ram:
            return "ramified"
        if self.name == "i":
            return "split" if p % 4 == 1 else "inert"
        return "split" if p % 3 == 1 else "inert"

    def prime_above(self, p):
        """A fixed pi with N pi = p for split p (cached)."""
        if p in self._pe:
            return self._pe[p]
        if self.name == "i":
            r = sqrt_mod(p - 1, p)                    # r^2 = -1
            pi = self.gcd((p, 0), (r, -1))            # r - i
        else:
            s = sqrt_mod(p - 3, p)                    # s^2 = -3
            r = (s - 1) * pow(2, -1, p) % p           # r^2 + r + 1 = 0
            pi = self.gcd((p, 0), (r, -1))            # r - omega
        assert self.norm(pi) == p, (p, pi)
        self._pe[p] = pi
        return pi

    def factor(self, x, nfac=None):
        """x = u * prod pi^e. Returns (u, [(pi, e, p, kind)]) with kind in split/inert/ramified;
        for split p the two primes are pi_p and conj(pi_p) (the fixed `prime_above`)."""
        n = self.norm(x)
        assert n > 0
        if nfac is None:
            nfac = factor_int(n)
        out = []
        y = x
        for p, e in sorted(nfac.items()):
            kind = self.split_type(p)
            if kind == "inert":
                assert e % 2 == 0
                for _ in range(e // 2):
                    y = self.div(y, (p, 0))
                out.append(((p, 0), e // 2, p, kind))
            elif kind == "ramified":
                for _ in range(e):
                    y = self.div(y, self.varpi)
                out.append((self.varpi, e, p, kind))
            else:
                pi = self.prime_above(p)
                pb = self.conj(pi)
                k = 0
                while k < e and self.divides(pi, y):
                    y = self.div(y, pi)
                    k += 1
                for _ in range(e - k):
                    y = self.div(y, pb)
                if k:
                    out.append((pi, k, p, kind))
                if e - k:
                    out.append((pb, e - k, p, kind))
        assert self.is_unit(y), (x, y)
        return y, out


# ---------------------------------------------------------------- integers

_PR = None
PRIME_BOUND = 120000


def _primes(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def factor_int(n):
    global _PR
    if _PR is None:
        _PR = _primes(PRIME_BOUND)
    n = abs(n)
    f = {}
    for p in _PR:
        if p * p > n:
            break
        if n % p == 0:
            k = 0
            while n % p == 0:
                n //= p
                k += 1
            f[p] = k
    if n > 1:
        assert n < PRIME_BOUND ** 2, n          # n is then prime
        f[n] = f.get(n, 0) + 1
    return f


def sqrt_mod(a, p):
    """Tonelli-Shanks, p odd prime, a a square mod p."""
    a %= p
    if a == 0:
        return 0
    assert pow(a, (p - 1) // 2, p) == 1, (a, p)
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def e(x):
    return cmath.exp(2j * cmath.pi * x)
