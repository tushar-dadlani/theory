#!/usr/bin/env python3
"""Barrucand-Cohn route check: for primes p = 1 mod 8 and the representation
p = x^2 + 8y^2 (x, y >= 0):  (-4)^((p-1)/8) = (-1)^y  (mod p),
and the intermediate facts used in BSDp1BC*.lean:
  leg(p, x) = chi8(x),  leg(p, y) = 1,  4^((p-1)/8) = chi8(x)  (mod p).
Also: (-4)^((p-1)/8) = (1+i)^((p-1)/2) and = (2/(a+b)) for p = a^2+b^2 (a odd),
and p = x^2 + 32y^2 iff (-4)^((p-1)/8) = 1."""
import sys
from math import isqrt


def isprime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def jacobi_symbol(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def sqrt_mod(c, p):
    return next(t for t in range(p) if (t * t - c) % p == 0)


def chi8(n):
    return {1: 1, 7: 1, 3: -1, 5: -1}.get(n % 8, 0)


def leg(p, a):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def is_sq(n):
    return n >= 0 and isqrt(n) ** 2 == n


N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
cnt = 0
for p in range(17, N, 8):
    if not isprime(p):
        continue
    K = (p - 1) // 8
    z = pow(-4, K, p)
    reps = [(isqrt(p - 8 * y * y), y) for y in range(isqrt(p // 8) + 1) if is_sq(p - 8 * y * y)]
    assert len(reps) == 1, (p, reps)
    for x, y in reps:
        assert z == (1 if y % 2 == 0 else p - 1), (p, x, y)
        assert leg(p, x) == chi8(x) and leg(p, y) == 1 and pow(4, K, p) == chi8(x) % p
    i = sqrt_mod(-1, p)
    assert pow(1 + i, (p - 1) // 2, p) == z
    a = next(a for a in range(1, p, 2) if is_sq(p - a * a))
    b = isqrt(p - a * a)
    assert jacobi_symbol(2, a + b) % p == z
    x32 = any(is_sq(p - 32 * y * y) for y in range(isqrt(p // 32) + 1))
    assert x32 == (z == 1)
    cnt += 1
print("ok", cnt, "primes p = 1 mod 8 below", N)
