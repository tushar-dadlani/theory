"""Numerical checks for Audit/RVZFinal1-3 (route T final assembly).

* A = zeta(2/3) - 2 zeta(1/3) from the q-series of the hexagonal zeta; A^2 = 3 wp(1/3).
* Lambert tail bound used in Lean: |q| <= 1/32, sum_n |q^n/(1-q^n)| <= 32/961.
* (u^2 wp'(1/3))^2 = 432 wp(1/3); contradiction margins for T_p != 0 under |Re Lambda| <= 1/20.
"""
import cmath
import math

w = complex(-0.5, math.sqrt(3) / 2)
q = cmath.exp(2j * math.pi * w)


def zeta(z):
    return (2 * math.pi / math.sqrt(3) * z + math.pi / math.tan(math.pi * z)
            + 4 * math.pi * sum(q**n / (1 - q**n) * cmath.sin(2 * math.pi * n * z) for n in range(1, 60)))


A = zeta(2 / 3) - 2 * zeta(1 / 3)
P = A * A / 3
print("|q| =", abs(q), "<= 1/32:", abs(q) <= 1 / 32)
print("A =", A, " main term -sqrt(3) pi =", -math.sqrt(3) * math.pi)
print("wp(1/3) = A^2/3 =", P)
r = abs(q)
tail = sum(r**n / (1 - r**n) for n in range(1, 60))
print("Lambert tail", tail, "<= 32/961 =", 32 / 961)
print("Lean lower bound |A| >= sqrt3*pi - 12 pi * 32/961 =", math.sqrt(3) * math.pi - 12 * math.pi * 32 / 961, ">= 2")
# x = u^2 wp'(1/3) T_p real; 6 pi Lambda = s3 * (-3/2) x, s3^2 = 3  =>  x^2 = 16 pi^2 Lambda^2 / 3
print("|Lambda| <= 1/20 => x^2 <=", 16 * math.pi**2 / 3 / 400, "<= 2/15 =", 2 / 15)
# T_p != 0: x^2 >= 432 |wp(1/3)| t^2 >= 432 t^2, 5184 t^3 >= 1  =>  x^2 >= 432 * 5184^(-2/3)
print("T_p != 0 => x^2 >=", 432 * 5184 ** (-2 / 3), "(with |wp|>=1); true value",
      432 * abs(P) * 5184 ** (-2 / 3))
