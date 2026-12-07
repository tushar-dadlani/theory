"""Exact elliptic-curve arithmetic over Q for the CM scoping study (docs/cm_continuation_scoping.md).

Pure Python, integers only (floats only in `fe_check`). No network, no external packages.

* invariants: b2..b8, c4, c6, Delta, j (as a Fraction);
* exact point counts mod p (Legendre symbol after completing the square; brute force at p = 2);
* a_n from a_p by the same recursion as `TDLean.Millennium.BSD.apk` / `an` (bad p: a_{p^k} = a_p^k);
* Kraus' criterion and Laska-Kraus-Connell reduction to the global minimal model over Q;
* a numerical check of the functional equation Phi(-u) = eps e^{2u} Phi(u),
  Phi(u) = sum a_n exp(-2 pi n e^u / sqrt N), which pins down the conductor N and the root number eps.
"""
from fractions import Fraction
from math import exp, pi, sqrt, isqrt


# ---------------------------------------------------------------- integers

def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def vp(p, n):
    if n == 0:
        return 10 ** 9
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def factor(n):
    n = abs(n)
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def kronecker(D, n):
    """Kronecker symbol (D/n) for n >= 1 (D any integer)."""
    res = 1
    for q, e in factor(n).items():
        if q == 2:
            if D % 2 == 0:
                return 0
            s = 1 if D % 8 in (1, 7) else -1
        else:
            s = legendre(D, q)
        res *= s ** e
    return res


# ---------------------------------------------------------------- curves

def invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    D = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return dict(b2=b2, b4=b4, b6=b6, b8=b8, c4=c4, c6=c6, disc=D)


def jinv(a):
    I = invariants(a)
    return Fraction(I["c4"] ** 3, I["disc"])


def count_points(a, p):
    """#E~(F_p) for the given integral model, projective (point at infinity included).

    Exactly the quantity `pointCount W p` of BSD.lean (affine solutions mod p plus one), so also correct at
    bad primes."""
    a1, a2, a3, a4, a6 = [x % p for x in a]
    if p == 2:
        n = 0
        for x in range(2):
            for y in range(2):
                if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % 2 == 0:
                    n += 1
        return n + 1
    n = 1
    for x in range(p):
        # (2y + a1 x + a3)^2 = 4(x^3 + a2 x^2 + a4 x + a6) + (a1 x + a3)^2
        t = (4 * (x * x * x + a2 * x * x + a4 * x + a6) + (a1 * x + a3) ** 2) % p
        n += 1 + legendre(t, p)
    return n


def ap(a, p):
    return p + 1 - count_points(a, p)


def an_table(a, N, disc=None):
    """[a_0 .. a_N] with a_0 = 0, by BSD.lean's recursion."""
    if disc is None:
        disc = invariants(a)["disc"]
    P = primes_upto(N)
    apv = {p: ap(a, p) for p in P}
    an = [0] + [1] * N
    for p in P:
        good = 1 if disc % p else 0
        # a_{p^k}
        pk = [1, apv[p]]
        q = p
        while q * p <= N:
            pk.append(apv[p] * pk[-1] - good * p * pk[-2])
            q *= p
        # multiply into an: for each n, a_n = prod over prime powers
        for m in range(p, N + 1, p):
            k = 0
            t = m
            while t % p == 0:
                t //= p
                k += 1
            an[m] *= pk[k]
    return an


# ---------------------------------------------------------------- minimal models

def kraus_ok(c4, c6):
    """Kraus (1989): (c4, c6) with 1728 | c4^3 - c6^2 (!= 0) are the invariants of an integral model iff
    v3(c6) != 2 and (c6 = -1 mod 4  or  (v2(c4) >= 4 and c6 = 0 or 8 mod 32))."""
    if (c4 ** 3 - c6 ** 2) % 1728 or c4 ** 3 == c6 ** 2:
        return False
    if vp(3, c6) == 2:
        return False
    if c6 % 4 == 3:
        return True
    return vp(2, c4) >= 4 and c6 % 32 in (0, 8)


def model_from_c4c6(c4, c6):
    """Cremona's reconstruction of an integral model from Kraus-admissible (c4, c6)."""
    b2 = (-c6) % 12
    if b2 > 6:
        b2 -= 12
    b4 = (b2 * b2 - c4) // 24
    b6 = (-b2 ** 3 + 36 * b2 * b4 - c6) // 216
    a1 = b2 % 2
    a3 = b6 % 2
    a2 = (b2 - a1) // 4
    a4 = (b4 - a1 * a3) // 2
    a6 = (b6 - a3) // 4
    a = (a1, a2, a3, a4, a6)
    I = invariants(a)
    assert I["c4"] == c4 and I["c6"] == c6, (c4, c6, a)
    return a


def minimal_model(a):
    """Global minimal model over Q (Laska-Kraus-Connell): divide (c4, c6) by u^4, u^6 as long as Kraus allows,
    prime by prime (Q has class number 1, so the local reductions glue)."""
    I = invariants(a)
    c4, c6, D = I["c4"], I["c6"], I["disc"]
    u = 1
    for p in factor(D):
        while True:
            q = u * p
            if c4 % q ** 4 == 0 and c6 % q ** 6 == 0 and D % q ** 12 == 0 and kraus_ok(c4 // q ** 4, c6 // q ** 6):
                u = q
            else:
                break
    return model_from_c4c6(c4 // u ** 4, c6 // u ** 6), u


def is_minimal(a):
    _, u = minimal_model(a)
    return u == 1


def short_model(A, B):
    """y^2 = x^3 + A x + B."""
    return (0, 0, 0, A, B)


def quad_twist(a, D):
    """A model of the quadratic twist by Q(sqrt D): y^2 = x^3 - 27 c4 D^2 x - 54 c6 D^3."""
    I = invariants(a)
    return short_model(-27 * I["c4"] * D * D, -54 * I["c6"] * D ** 3)


# ---------------------------------------------------------------- functional equation (numerical)

def fe_check(an, N, us=(0.05, 0.13, 0.31)):
    """Return (eps, max relative defect) for Phi(-u) = eps e^{2u} Phi(u)."""
    beta = 2 * pi / sqrt(N)
    nmax = len(an) - 1

    def Phi(u):
        lam = beta * exp(u)
        s = 0.0
        for n in range(1, nmax + 1):
            t = lam * n
            if t > 60:
                break
            s += an[n] * exp(-t)
        return s

    ratios = []
    for u in us:
        r = Phi(-u) / (exp(2 * u) * Phi(u))
        ratios.append(r)
    eps = 1 if ratios[0] > 0 else -1
    return eps, max(abs(r - eps) for r in ratios)


def an_len_for(N, umax=0.31):
    """Number of terms needed in fe_check: lambda n <= 60 at u = -umax."""
    beta = 2 * pi / sqrt(N)
    return int(60 / (beta * exp(-umax))) + 2
