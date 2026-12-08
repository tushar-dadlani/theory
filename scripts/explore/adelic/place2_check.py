"""Place 2 of the sextic twists y^2 = x^3 + D over Z[omega] (adelic-lite, BSDAdelTwo*).

Lean's `lam2 D z = q2 D (N z) * chiL 2 z ^ (2 + v2 D)` depends on D only through
  s3 = q2 D 3, s5 = q2 D 5  (q2 D t = chi4(t)^a chi8(t)^v2(D) on odd t, a = [D<0] + sum_{l = 3 (4)} e_l)
  c  = (2 + v2 D) % 3       (lam2 D omega = omega^c, chiL 2 = reduction mod 2)
(a) the 12 classes: conductor exponent e2, tau = L_{2^e}(lam2, 1) with the Lean additive character
    e(im(beta gamma)/q), the box identity L(gamma) = conj lam(gamma) tau for all gamma mod q;
(b) acceptance: for sixth-power-free D, the class formula against hecke.py's lambda_2 (computed by CRT
    from the global psi/id, independently of any local formula), up to complex conjugation.
Run: python3 -I place2_check.py
"""
import cmath
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

W = cmath.exp(2j * cmath.pi / 3)
UNITS = {0: (1, 0), 1: (1, 1), 2: (0, 1), 3: (-1, 0), 4: (-1, -1), 5: (0, -1)}


def mul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u - y * v)


def nrm(a):
    x, y = a
    return x * x - x * y + y * y


def P(c, z):
    x, y = z[0] % 2, z[1] % 2
    if (x, y) == (0, 0):
        return (0, 0)
    if (x, y) == (1, 0):
        return (1, 0)
    if (x, y) == (0, 1):
        return UNITS[(2 * c) % 6]
    return UNITS[(4 * c) % 6]


def Q(s3, s5, t):
    return {1: 1, 3: s3, 5: s5, 7: s3 * s5}.get(t % 8, 0)


def lam(cls, z):
    s3, s5, c = cls
    p = P(c, z)
    if p == (0, 0):
        return (0, 0)
    q = Q(s3, s5, nrm(z))
    return (q * p[0], q * p[1])


def e2(cls):
    s3, s5, c = cls
    if s5 == -1:
        return 3
    if s3 == -1:
        return 2
    return 1 if c != 0 else 0


def toC(a):
    return a[0] + a[1] * W


def L(cls, q, g):
    s = 0
    for x in range(q):
        for y in range(q):
            b = (x, y)
            s += toC(lam(cls, b)) * cmath.exp(2j * cmath.pi * (mul(b, g)[1] % q) / q)
    return s


def cls_of(D):
    v, t = 0, D
    while t % 2 == 0:
        t //= 2
        v += 1
    a = (t % 4 == 3)                  # [D<0] + #(l = 3 mod 4) = [odd part = 3 mod 4]
    chi4 = {1: 1, 3: -1}
    chi8 = {1: 1, 3: -1, 5: -1, 7: 1}
    s3 = chi4[3] ** a * chi8[3] ** v
    s5 = chi4[1] ** a * chi8[5] ** v
    return (s3, s5, (2 + v) % 3)


def part_a():
    print("class (s3, s5, c) -> e2, tau, tau / 2^e2, box identity")
    for cls in itertools.product([1, -1], [1, -1], [0, 1, 2]):
        e = e2(cls)
        q = 2 ** e
        tau = L(cls, q, (1, 0))
        ok = all(abs(L(cls, q, (x, y)) - toC(lam(cls, (x, y))).conjugate() * tau) < 1e-9
                 for x in range(q) for y in range(q))
        per = all(lam(cls, (x, y)) == lam(cls, (x % q, y % q)) for x in range(8) for y in range(8))
        print(f"  {cls}: e2 = {e}, tau = {tau.real:+.6f}{tau.imag:+.6f}i, tau/q = {(tau / q).real:+.3f}, "
              f"box {ok}, periodic mod q {per}")


def part_b():
    from hecke import Curve, Assembly
    Ds = [D for D in range(-70, 71) if D != 0] + [16 * E for E in (-7, -3, 1, 5, -11, 13)] + \
         [32, -32, 64 * 3, -128, 256, 512 * 3, -1024]
    bad = 0
    n = 0
    for D in Ds:
        C = Curve("sextic", D)
        if C.D != D:
            continue
        A = Assembly(C)
        Lc = A.loc[2]
        cls = cls_of(D)
        same = conj = True
        for x in range(8):
            for y in range(8):
                if nrm((x, y)) % 2 == 0:
                    continue
                hv = Lc.val((x, y))
                mv = lam(cls, (x, y))
                same &= hv == mv
                conj &= hv == (mv[0] - mv[1], -mv[1])
        n += 1
        if not (same or conj) or Lc.exps[0] != e2(cls):
            bad += 1
            print("  MISMATCH", D, cls, Lc.exps, same, conj)
    print(f"acceptance: {n} sixth-power-free D, mismatches {bad}")


if __name__ == "__main__":
    part_a()
    part_b()
