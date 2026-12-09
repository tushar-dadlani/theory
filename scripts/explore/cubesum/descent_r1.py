"""Rank-1 cube sums x^3 + y^3 = p, p = 4, 7, 8 (mod 9) (root number -1): data for the Lean descent
(Audit/BridgeBSDCubeR1{Low,Kum,Trip,Group,Alg}).

E_p = Ecs p : Y^2 = X^3 - 432 p^2,  X = 12p/(x+y), Y = 36p(x-y)/(x+y),  delta = 12 p sqrt(-3).

1. A point: the smallest primitive x^3 + y^3 = p z^3 found by search (67: from a 3-cover).
2. Selmer groups of both 3-isogenies (cslib.selA / selB): #Sel^(alpha) = #Sel^(d) = 3 for all
   twelve targets, so rank <= s_A + s_B - 1 = 1 (Sel^(d) is only the torsion image {1, p, p^2}).
3. Lower bound (BridgeBSDCubeR1Low): a multiple kS (k = 1 or 3) with odd x-numerator, v_2(x) <= 0,
   has infinite order (v_2(x(2P)) = v_2(x(P)) - 2).
4. Inert p = 8 (mod 9): Y_S + delta = omega^k gamma^3 with gamma in Z[sqrt(-3)] (BridgeBSDCubeR1Alg).
   Split p = 4, 7 (mod 9): no unit class; Sel^(alpha) = {1, xi, xi^2}, xi = pi pibar^2 (times a unit).
5. Checks of the identities used in Lean: tripling 3Q = (a^2 + 3b^2, a^3 - 9ab^2),
   a = (y^3 - x^3)/(xy), b = -p/(xy), and doubling 2Q = W(y2, x2).
"""
import sys
import os
import cmath
from fractions import Fraction as F
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cslib  # noqa: E402

TARGETS = [7, 13, 17, 31, 43, 53, 61, 67, 71, 79, 89, 97]
PTS = {7: (2, -1, 1), 13: (7, 2, 3), 17: (18, -1, 7), 31: (137, -65, 42), 43: (7, 1, 2),
       53: (1872, -1819, 217), 61: (5, -4, 1), 67: (5353, 1208, 1323), 71: (197, -126, 43),
       79: (13, -4, 3), 89: (53, 36, 13), 97: (14, -5, 3)}


def add(P, Q, D):
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = 3 * x1 * x1 / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, -(lam * (x3 - x1) + y1))


def W(p, x, y):
    return (12 * p / (x + y), 36 * p * (x - y) / (x + y))


def km(u, v):
    return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def kcube(u):
    return km(u, km(u, u))


def unit_class(p, Y):
    """(k, gamma) with Y + 12p s = omega^k gamma^3, gamma = (a, b) small rationals, or None."""
    beta = (Y, F(12 * p))
    om2 = (F(-1, 2), F(-1, 2))
    for k in range(3):
        t = beta
        for _ in range(k):
            t = km(t, om2)
        c = complex(float(t[0]), float(t[1]) * 3 ** 0.5)
        for j in range(3):
            g = cmath.rect(abs(c) ** (1 / 3), (cmath.phase(c) + 2 * cmath.pi * j) / 3)
            a = F(g.real).limit_denominator(10 ** 6)
            b = F(g.imag / 3 ** 0.5).limit_denominator(10 ** 6)
            if kcube((a, b)) == t:
                return k, (a, b)
    return None


def main():
    for p in TARGETS:
        x, y, z = PTS[p]
        assert x ** 3 + y ** 3 == p * z ** 3 and gcd(gcd(x, y), z) == 1
        xs, ys = F(x, z), F(y, z)
        D = -432 * p * p
        S = W(p, xs, ys)
        assert S[1] ** 2 == S[0] ** 3 + D
        A, ua = cslib.selA(p)
        B, ub = cslib.selB(p)
        assert not ua and not ub
        # lower-bound point
        Q, m = S, 1
        while Q[0].numerator % 2 == 0:
            Q, m = add(Q, S, D), m + 1
        # identities
        Q2 = add(S, S, D)
        x2 = xs * (xs ** 3 + 2 * ys ** 3) / (xs ** 3 - ys ** 3)
        y2 = -ys * (2 * xs ** 3 + ys ** 3) / (xs ** 3 - ys ** 3)
        Q3 = add(Q2, S, D)
        a = (ys ** 3 - xs ** 3) / (xs * ys)
        b = -p / (xs * ys)
        ok = W(p, y2, x2) == Q2 and Q3 == (a * a + 3 * b * b, a ** 3 - 9 * a * b * b)
        uc = unit_class(p, S[1]) if p % 3 == 2 else None
        print(f"p={p:3d} p%9={p % 9} S=({x}/{z},{y}/{z}) #SelA={len(A)} #SelD={len(B)} "
              f"rank<={cslib.dim3(len(A)) + cslib.dim3(len(B)) - 1} "
              f"lowpt={m}S ids={ok} unitclass={uc}")


if __name__ == "__main__":
    main()
