"""Shared exact arithmetic for the PairCong consolidation scoping (docs/paircong_consolidation.md).

Plain Python, no sympy.  Three layers:

* GP  : polynomials over Z[i]/2^K (coefficient lists of (re, im) pairs, low degree first), products by
        Kronecker substitution, reduction modulo a MONIC polynomial by Barrett (mu = floor(X^2n / F)).
* F2  : polynomials over F_2 as Python ints (bit k = coeff of X^k); products by "spread" Kronecker
        substitution (one s-bit slot per coefficient, parity taken afterwards), reduction by Barrett.
* MP  : small multivariate polynomials over Z[i] (dict exponent-tuple -> (re, im)), exact, for
        deriving and checking the good-model formulas symbolically.

Also: the division polynomial of the GOOD MODEL of y^2 = x^3 - (1+2i)x over Z[i] (x-only EDS, no
division), so that the good-coordinate polynomials can be computed mod 2^K with K small.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


# ============================================================== Gaussian integers (pairs)
def gm(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def ga(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gs(a, b):
    return (a[0] - b[0], a[1] - b[1])


def gneg(a):
    return (-a[0], -a[1])


def gconj(a):
    return (a[0], -a[1])


def v2(n):
    return (n & -n).bit_length() - 1 if n else 10 ** 9


def vg(z):
    """(1+i)-adic valuation of a Gaussian integer."""
    return v2(z[0] * z[0] + z[1] * z[1])


def odd(z):
    """unit mod (1+i)  <=>  a + b odd."""
    return (z[0] + z[1]) % 2 == 1


# ============================================================== GP: polys over Z[i]/2^K
class Ring2K:
    def __init__(self, K):
        self.K = K
        self.M = 1 << K

    def norm(self, a):
        M = self.M
        return [(x % M, y % M) for (x, y) in a]

    def trim(self, a):
        a = list(a)
        while a and a[-1] == (0, 0):
            a.pop()
        return a

    def add(self, a, b):
        M = self.M
        n = max(len(a), len(b))
        out = []
        for k in range(n):
            x = a[k] if k < len(a) else (0, 0)
            y = b[k] if k < len(b) else (0, 0)
            out.append(((x[0] + y[0]) % M, (x[1] + y[1]) % M))
        return out

    def sub(self, a, b):
        M = self.M
        n = max(len(a), len(b))
        out = []
        for k in range(n):
            x = a[k] if k < len(a) else (0, 0)
            y = b[k] if k < len(b) else (0, 0)
            out.append(((x[0] - y[0]) % M, (x[1] - y[1]) % M))
        return out

    def scal(self, c, a):
        M = self.M
        return [((c[0] * x - c[1] * y) % M, (c[0] * y + c[1] * x) % M) for (x, y) in a]

    def _pack(self, coeffs, w):
        A = 0
        for c in reversed(coeffs):
            A = (A << w) | c
        return A

    def _unpack(self, C, n, w):
        mask = (1 << w) - 1
        out = []
        for _ in range(n):
            out.append(C & mask)
            C >>= w
        return out

    def mul(self, a, b):
        if not a or not b:
            return []
        M = self.M
        n = len(a) + len(b) - 1
        w = 2 * self.K + 2 + max(len(a), len(b)).bit_length() + 1
        ar = self._pack([x for x, _ in a], w)
        ai = self._pack([y for _, y in a], w)
        br = self._pack([x for x, _ in b], w)
        bi = self._pack([y for _, y in b], w)
        rr = self._unpack(ar * br, n, w)
        ii = self._unpack(ai * bi, n, w)
        ss = self._unpack((ar + ai) * (br + bi), n, w)
        return [((rr[k] - ii[k]) % M, (ss[k] - rr[k] - ii[k]) % M) for k in range(n)]

    def ev(self, a, z):
        """evaluate at a Gaussian integer z."""
        M = self.M
        r = (0, 0)
        for c in reversed(a):
            r = ((r[0] * z[0] - r[1] * z[1] + c[0]) % M, (r[0] * z[1] + r[1] * z[0] + c[1]) % M)
        return r

    def inv_unit(self, z):
        """inverse of an odd Gaussian integer mod 2^K."""
        M = self.M
        n = (z[0] * z[0] + z[1] * z[1]) % M
        ni = pow(n, -1, M)
        return ((z[0] * ni) % M, (-z[1] * ni) % M)

    def shift(self, a, c):
        """a(X + c)."""
        M = self.M
        a = [list(z) for z in a]
        n = len(a) - 1
        cr, ci = c
        for i in range(n):
            for j in range(n - 1, i - 1, -1):
                xr, xi = a[j + 1]
                a[j][0] = (a[j][0] + cr * xr - ci * xi) % M
                a[j][1] = (a[j][1] + cr * xi + ci * xr) % M
        return [tuple(z) for z in a]

    def compose(self, a, b, modF=None):
        """a(b(X)) (optionally mod a Barrett modulus)."""
        r = []
        for c in reversed(a):
            r = self.mul(r, b) if r else []
            r = self.add(r, [c])
            if modF is not None:
                r = modF.red(r)
        return r


class MonicMod:
    """reduction modulo a monic F (over Z[i]/2^K) by Barrett."""

    def __init__(self, R, F):
        self.R = R
        F = R.trim(R.norm(F))
        assert F[-1] == (1, 0), 'F must be monic'
        self.F = F
        self.n = len(F) - 1
        n = self.n
        # mu = floor(X^{2n} / F), degree n, by long division (once)
        num = [(0, 0)] * (2 * n) + [(1, 0)]
        self.mu = self._divmod_slow(num)[0]

    def _divmod_slow(self, a):
        R, F, n = self.R, self.F, self.n
        M = R.M
        a = [list(z) for z in a]
        q = [(0, 0)] * max(0, len(a) - n)
        for k in range(len(a) - 1, n - 1, -1):
            c = a[k]
            if c == [0, 0]:
                continue
            q[k - n] = (c[0], c[1])
            for j in range(n + 1):
                f = F[j]
                a[k - n + j][0] = (a[k - n + j][0] - (c[0] * f[0] - c[1] * f[1])) % M
                a[k - n + j][1] = (a[k - n + j][1] - (c[0] * f[1] + c[1] * f[0])) % M
        return q, [tuple(z) for z in a[:n]]

    def red(self, a):
        R, n = self.R, self.n
        a = R.norm(a)
        while len(a) > 2 * n:      # pre-reduce very long inputs in chunks
            hi = a[n:]
            a = R.add(a[:n], R.mul(hi, self.xn_mod()))
        if len(a) <= n:
            return a + [(0, 0)] * (n - len(a))
        hi = a[n:]
        q = R.mul(hi, self.mu)[n:]
        r = R.sub(a, R.mul(q, self.F))
        r = r[:n] + []
        assert all(z == (0, 0) for z in R.sub(a, R.mul(q, self.F))[n:]), 'Barrett failed'
        return r + [(0, 0)] * (n - len(r))

    def xn_mod(self):
        if not hasattr(self, '_xn'):
            self._xn = self.R.norm([gneg(c) for c in self.F[:-1]])
        return self._xn

    def mul(self, a, b):
        return self.red(self.R.mul(a, b))

    def pw(self, a, e):
        r = [(1, 0)] + [(0, 0)] * (self.n - 1)
        while e:
            if e & 1:
                r = self.mul(r, a)
            e >>= 1
            if e:
                a = self.mul(a, a)
        return r

    def inv(self, a, F2ctx, f2inv=None):
        """inverse of a unit mod (F, 2^K): F_2 inverse (xgcd, or the callable f2inv), then Newton lifting."""
        R = self.R
        abar = gp_to_f2(a)
        ib = F2ctx.inv(abar) if f2inv is None else f2inv(abar)
        assert ib is not None, 'not a unit mod (1+i)'
        x = f2_to_gp(ib, self.n)
        # Newton: x <- x (2 - a x); precision doubles in (1+i)-adic terms
        for _ in range(2 * R.K.bit_length() + 4):
            ax = self.mul(a, x)
            x = self.mul(x, R.sub([(2, 0)], ax))
        assert self.mul(a, x)[0] == (1, 0) and all(z == (0, 0) for z in self.mul(a, x)[1:])
        return x


def gp_to_f2(a):
    """reduction mod (1+i): a + bi -> a + b mod 2."""
    r = 0
    for k, (x, y) in enumerate(a):
        if (x + y) & 1:
            r |= 1 << k
    return r


def f2_to_gp(b, n):
    return [((b >> k) & 1, 0) for k in range(n)]


# ============================================================== F2[X] as ints
def f2_mul_slow(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def f2_divmod(a, m):
    dm = m.bit_length()
    q = 0
    while a.bit_length() >= dm:
        s = a.bit_length() - dm
        q ^= 1 << s
        a ^= m << s
    return q, a


def f2_mod(a, m):
    return f2_divmod(a, m)[1]


def f2_gcd(a, b):
    while b:
        a, b = b, f2_mod(a, b)
    return a


def f2_xgcd(a, b):
    """returns (g, s, t) with s a + t b = g."""
    r0, r1, s0, s1, t0, t1 = a, b, 1, 0, 0, 1
    while r1:
        q, r = f2_divmod(r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, s0 ^ f2_mul_slow(q, s1)
        t0, t1 = t1, t0 ^ f2_mul_slow(q, t1)
    return r0, s0, t0


def f2_deriv(a):
    r, k = 0, 1
    a >>= 1
    while a:
        if a & 1 and k % 2 == 1:
            r |= 1 << (k - 1)
        a >>= 1
        k += 1
    return r


def spread(a, s):
    r, k = 0, 0
    while a:
        if a & 1:
            r |= 1 << (s * k)
        a >>= 1
        k += 1
    return r


def unspread(a, s):
    r, k = 0, 0
    mask = (1 << s) - 1
    while a:
        if a & mask & 1:
            r |= 1 << k
        a >>= s
        k += 1
    return r


class F2Mod:
    """arithmetic in F_2[X]/(m), elements stored in spread form (s-bit slots) for fast products."""

    def __init__(self, m):
        self.m = m
        self.n = m.bit_length() - 1
        n = self.n
        self.s = (4 * n + 4).bit_length() + 1
        s = self.s
        self.par = sum(1 << (s * k) for k in range(4 * n + 4))
        mu, _ = f2_divmod(1 << (2 * n), m)
        self.mu_s = spread(mu, s)
        self.m_s = spread(m, s)
        self.low = (1 << (s * n)) - 1

    def S(self, a):          # plain -> spread (reduced)
        return self.red(spread(a, self.s))

    def P(self, a):          # spread -> plain
        return unspread(a, self.s)

    def red(self, a):
        s, n = self.s, self.n
        hi = a >> (s * n)
        if not hi:
            return a
        q = ((hi * self.mu_s) & self.par) >> (s * n)
        r = (a ^ ((q * self.m_s) & self.par))
        assert r >> (s * n) == 0
        return r

    def mul(self, a, b):
        return self.red((a * b) & self.par)

    def add(self, a, b):
        return a ^ b

    def pw(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = self.mul(r, a)
            e >>= 1
            if e:
                a = self.mul(a, a)
        return r

    def inv(self, a_plain):
        g, s_, t_ = f2_xgcd(a_plain, self.m)
        if g != 1:
            return None
        return f2_mod(s_, self.m)

    def is_unit_plain(self, a_plain):
        return f2_gcd(a_plain, self.m) == 1


# ============================================================== MP: multivariate over Z[i], exact
class MP:
    __slots__ = ('t',)

    def __init__(self, t=None):
        self.t = {k: v for k, v in (t or {}).items() if v != (0, 0)}

    @staticmethod
    def const(c, nv):
        if isinstance(c, int):
            c = (c, 0)
        return MP({(0,) * nv: c})

    @staticmethod
    def var(j, nv):
        e = [0] * nv
        e[j] = 1
        return MP({tuple(e): (1, 0)})

    def __add__(s, o):
        t = dict(s.t)
        for k, v in o.t.items():
            t[k] = ga(t.get(k, (0, 0)), v)
        return MP(t)

    def __neg__(s):
        return MP({k: gneg(v) for k, v in s.t.items()})

    def __sub__(s, o):
        return s + (-o)

    def __mul__(s, o):
        if isinstance(o, tuple):
            return MP({k: gm(v, o) for k, v in s.t.items()})
        t = {}
        for k1, v1 in s.t.items():
            for k2, v2_ in o.t.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                t[k] = ga(t.get(k, (0, 0)), gm(v1, v2_))
        return MP(t)

    def __pow__(s, e):
        nv = len(next(iter(s.t))) if s.t else 1
        r = MP.const(1, nv)
        for _ in range(e):
            r = r * s
        return r

    def iszero(s):
        return not s.t

    def div_const(s, c):
        """exact division by a Gaussian integer c (asserts exactness)."""
        n = c[0] * c[0] + c[1] * c[1]
        out = {}
        for k, v in s.t.items():
            w = gm(v, gconj(c))
            assert w[0] % n == 0 and w[1] % n == 0, ('not divisible', k, v, c)
            out[k] = (w[0] // n, w[1] // n)
        return MP(out)

    def content_v(s):
        return min(vg(v) for v in s.t.values()) if s.t else 10 ** 9

    def red1i(s):
        """reduction mod (1+i) -> dict of exponents with odd coefficient (F_2)."""
        return {k for k, v in s.t.items() if odd(v)}


# ============================================================== curves
D = (1, 2)            # D = 1 + 2i
Dc = (1, -2)
I = (0, 1)

# good model of y^2 = x^3 - D x over Z[i]:  x = 2iX + 1  (EllGoodModel.weier_good)
GOOD_A = ((1, -1), (0, -1), (1, -2), (0, 2), (1, 1))     # a1 a2 a3 a4 a6


def b_invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = ga(gm(a1, a1), gm((4, 0), a2))
    b4 = ga(gm((2, 0), a4), gm(a1, a3))
    b6 = ga(gm(a3, a3), gm((4, 0), a6))
    b8 = gs(ga(ga(gm(gm(a1, a1), a6), gm((4, 0), gm(a2, a6))), gm(a2, gm(a3, a3))),
            ga(gm(a1, gm(a3, a4)), gm(a4, a4)))
    return b2, b4, b6, b8


def good_divpoly(p, R):
    """psi_p of the good model as a polynomial in X over Z[i]/2^K (odd p), x-only EDS without division:
    psi_n = f_n (n odd), psi_n = psi_2 f_n (n even), psi_2^2 = B(X) = 4X^3 + b2 X^2 + 2 b4 X + b6."""
    b2, b4, b6, b8 = b_invariants(GOOD_A)
    Bx = R.norm([b6, gm((2, 0), b4), b2, (4, 0)])
    B2 = R.mul(Bx, Bx)
    f = {0: [], 1: [(1, 0)], 2: [(1, 0)]}
    # psi_3 = 3x^4 + b2 x^3 + 3 b4 x^2 + 3 b6 x + b8
    f[3] = R.norm([b8, gm((3, 0), b6), gm((3, 0), b4), b2, (3, 0)])
    # psi_4 / psi_2 = 2x^6 + b2 x^5 + 5 b4 x^4 + 10 b6 x^3 + 10 b8 x^2 + (b2 b8 - b4 b6) x + (b4 b8 - b6^2)
    f[4] = R.norm([gs(gm(b4, b8), gm(b6, b6)), gs(gm(b2, b8), gm(b4, b6)), gm((10, 0), b8),
                   gm((10, 0), b6), gm((5, 0), b4), b2, (2, 0)])
    memo = f

    def F(n):
        if n in memo:
            return memo[n]
        m = n // 2
        if n % 2:
            if m % 2 == 0:
                r = R.sub(R.mul(B2, R.mul(F(m + 2), R.mul(F(m), R.mul(F(m), F(m))))),
                          R.mul(F(m - 1), R.mul(F(m + 1), R.mul(F(m + 1), F(m + 1)))))
            else:
                r = R.sub(R.mul(F(m + 2), R.mul(F(m), R.mul(F(m), F(m)))),
                          R.mul(B2, R.mul(F(m - 1), R.mul(F(m + 1), R.mul(F(m + 1), F(m + 1))))))
        else:
            r = R.mul(F(m), R.sub(R.mul(F(m + 2), R.mul(F(m - 1), F(m - 1))),
                                  R.mul(F(m - 2), R.mul(F(m + 1), F(m + 1)))))
        r = R.trim(r)
        memo[n] = r
        return r
    return F(p)


def descend_u(FX, R):
    """write a polynomial FX(X) as Fu(X^2 - iX); returns Fu (asserts the X-part vanishes)."""
    g = [(0, 0), R.norm([(0, -1)])[0], (1, 0)]        # X^2 - iX  (monic)
    digits = []
    a = R.trim(list(FX))
    while a:
        # divide by g: a = q g + r, deg r < 2
        a2 = [list(z) for z in a]
        M = R.M
        q = [(0, 0)] * max(0, len(a2) - 2)
        for k in range(len(a2) - 1, 1, -1):
            c = a2[k]
            if c == [0, 0]:
                continue
            q[k - 2] = (c[0], c[1])
            for j in range(3):
                f = g[j]
                a2[k - 2 + j][0] = (a2[k - 2 + j][0] - (c[0] * f[0] - c[1] * f[1])) % M
                a2[k - 2 + j][1] = (a2[k - 2 + j][1] - (c[0] * f[1] + c[1] * f[0])) % M
        r0 = tuple(a2[0])
        r1 = tuple(a2[1]) if len(a2) > 1 else (0, 0)
        assert r1 == (0, 0), 'not a polynomial in X^2 - iX'
        digits.append(r0)
        a = R.trim(q)
    return digits


def primary(p):
    import math
    for b in range(0, math.isqrt(p) + 1, 2):
        a = math.isqrt(p - b * b)
        if a * a == p - b * b and a % 2:
            for sa in (a, -a):
                for sb in (b, -b):
                    x, y = sa - 1, sb
                    if (x + y) % 4 == 0 and (y - x) % 4 == 0:
                        return sa, sb
