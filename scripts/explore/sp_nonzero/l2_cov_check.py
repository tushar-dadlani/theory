"""L2.1 sanity checks: change of variables for the b-invariant EDS parameters (B, f3, f4).

Checks, with random integers, that the translation x = X + r maps (B, f3, f4) at b to the same at b'
(standard b-transformation), with and without the relation 4 b8 = b2 b6 - b4^2.
Run: python3 -I scripts/explore/sp_nonzero/l2_cov_check.py   (< 1 s)
"""
import random


def B(b, x):
    b2, b4, b6, b8 = b
    return 4 * x**3 + b2 * x**2 + 2 * b4 * x + b6


def f3(b, x):
    b2, b4, b6, b8 = b
    return 3 * x**4 + b2 * x**3 + 3 * b4 * x**2 + 3 * b6 * x + b8


def f4(b, x):
    b2, b4, b6, b8 = b
    return (2 * x**6 + b2 * x**5 + 5 * b4 * x**4 + 10 * b6 * x**3 + 10 * b8 * x**2
            + (b2 * b8 - b4 * b6) * x + (b4 * b8 - b6**2))


def tr(b, r):
    b2, b4, b6, b8 = b
    return (b2 + 12 * r, b4 + r * b2 + 6 * r * r, b6 + 2 * r * b4 + r * r * b2 + 4 * r**3,
            b8 + 3 * r * b6 + 3 * r * r * b4 + r**3 * b2 + 3 * r**4)


random.seed(1)
for rel in [False, True]:
    ok = [True] * 3
    for _ in range(200):
        b2, b4, b6, b8 = [random.randint(-9, 9) for _ in range(4)]
        if rel:
            b2 *= 2
            b6 *= 2
            b4 *= 2
            b8 = (b2 * b6 - b4 * b4) // 4
        b = (b2, b4, b6, b8)
        r = random.randint(-5, 5)
        X = random.randint(-7, 7)
        bb = tr(b, r)
        ok[0] &= B(b, X + r) == B(bb, X)
        ok[1] &= f3(b, X + r) == f3(bb, X)
        ok[2] &= f4(b, X + r) == f4(bb, X)
    print("relation imposed" if rel else "free b's", "B,f3,f4 translation-invariant:", ok)
