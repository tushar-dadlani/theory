"""Shared helpers for the C3' scoping (docs/c3prime_scoping.md). Pure Python, no numpy.

All counts are over Z^3 (signs included), as in Lean `BSDTheta3h1.repA/repB`.
"""
from math import isqrt


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


def theta_diag(coeffs, N):
    """r(n) = #{v in Z^k : sum c_i v_i^2 = n} for all n <= N (list)."""
    r = [0] * (N + 1)
    r[0] = 1
    for c in coeffs:
        new = [0] * (N + 1)
        terms = [(0, 1)] + [(c * v * v, 2) for v in range(1, isqrt(N // c) + 1)]
        for n in range(N + 1):
            rn = r[n]
            if rn:
                for t, m in terms:
                    if n + t > N:
                        break
                    new[n + t] += m * rn
        r = new
    return r


def classno_4N_mod8_1(N):
    """h(-4n) for every n <= N with n = 1 (mod 8), by counting reduced forms (a, 2b, c), ac - b^2 = n.

    Reduced: |2b| <= a <= c, and b >= 0 when 2|b| = a or a = c.  For n = 1 (mod 8) prime all forms of
    discriminant -4n are primitive (see the scoping note), so this is h(-4p) at primes.
    For composite n it counts all (also imprimitive) reduced forms; only used at primes.
    """
    h = [0] * (N + 1)
    a = 1
    while 3 * a * a <= 4 * N:
        for b in range(-(a // 2), a // 2 + 1):
            if 2 * abs(b) == a and b < 0:
                continue
            # c >= a ; n = a c - b^2 = 1 (mod 8)
            c0 = a
            n0 = a * c0 - b * b
            # find first c >= a with n = 1 mod 8
            for d in range(8):
                if (n0 + a * d) % 8 == 1:
                    break
            else:
                continue
            c = c0 + d
            step = 8  # a*8 keeps n mod 8
            # smallest step s with a*s = 0 mod 8
            g = 8 // __import__("math").gcd(a, 8)
            step = g
            # all c in [c, inf) with c = c (mod g) give n = 1 mod 8
            c = c0 + (d % g)
            n = a * c - b * b
            if c == a and b < 0:
                c += step
                n += a * step
            while n <= N:
                h[n] += 1
                c += step
                n += a * step
        a += 1
    return h


def is_x2_plus_ky2(p, k):
    """number of (x, y) with x, y > 0 and x^2 + k y^2 = p."""
    cnt = 0
    y = 1
    while k * y * y < p:
        r = p - k * y * y
        x = isqrt(r)
        if x * x == r and x > 0:
            cnt += 1
        y += 1
    return cnt


def two_squares(p):
    """p = a^2 + b^2, a odd, b even, a,b > 0 (p = 1 mod 4 prime)."""
    b = 2
    while b * b < p:
        r = p - b * b
        a = isqrt(r)
        if a * a == r:
            return a, b
        b += 2
    raise ValueError(p)


def delta(p):
    """delta(p) of docs/l4_scoping.md: 1 iff [p=1 (16) and (2/p)_4=-1] or [p=9 (16) and (2/p)_4=1].
    (2/p)_4 = 1 iff p = x^2 + 64 y^2 (Gauss)."""
    q4 = 1 if is_x2_plus_ky2(p, 64) else -1
    if p % 16 == 1:
        return 1 if q4 == -1 else 0
    return 1 if q4 == 1 else 0


def legendre(a, p):
    t = pow(a % p, (p - 1) // 2, p)
    return -1 if t == p - 1 else t
