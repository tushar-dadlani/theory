"""Sanity checks for the elementary Sylvester-Pepin-Lucas descent (A1, Lean: BSDCubeSPL).

x^3 + y^3 = p z^3, gcd(x, y) = 1, p prime = 2, 5 (mod 9).
alpha = x + y w (w^2 = -1 - w), N(alpha) = x^2 - xy + y^2.
Case 1 (3 does not divide z): alpha = w^k d^3; k = 0, 1 die mod 9, k = 2 descends.
Case 2 (3 | z): alpha = (1 - w) w^j d^3; j = 1, 2 die mod 27, j = 0 descends.
"""
import math


def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


W = (0, 1)
L = (1, -1)


def cube(d):
    return mul(d, mul(d, d))


def F(u, v):
    return u**3 + 3 * u * u * v - 6 * u * v * v + v**3


def G(u, v):
    return u**3 - 3 * u * u * v + v**3


ok = True
for u in range(-6, 7):
    for v in range(-6, 7):
        c = cube((u, v))
        a0 = c
        a1 = mul(W, c)
        a2 = mul(W, a1)
        ok &= sum(a0) == F(u, v) and sum(a1) == F(v, u)
        ok &= sum(a2) == -(u + v) * (2 * u - v) * (u - 2 * v)
        b0 = mul(L, c)
        b1 = mul(W, b0)
        b2 = mul(W, b1)
        ok &= sum(b0) == 9 * u * v * (u - v) and sum(b1) == 3 * G(u, v) and sum(b2) == -3 * G(v, u)
print("identities", ok)
print("F mod 9 values", sorted({F(u, v) % 9 for u in range(9) for v in range(9)}))
kill = all((G(u, v) - 3 * p * a**3) % 27 != 0
           for u in range(9) for v in range(9) if u % 3 or v % 3
           for a in range(3) for p in (2, 5))
print("G kill mod 27", kill)
for p in (2, 5, 11, 23, 29, 41):
    sols = []
    for x in range(-300, 301):
        for y in range(x, 301):
            s = x**3 + y**3
            if s == 0 or s % p or math.gcd(x, y) != 1:
                continue
            t = s // p
            r = round(abs(t) ** (1 / 3)) * (1 if t > 0 else -1)
            for z in (r - 1, r, r + 1):
                if z**3 == t:
                    sols.append((x, y, z))
    print(p, sols)
