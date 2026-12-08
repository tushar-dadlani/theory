"""Q1 supplement: search for a rational point R on the minimal model y^2 + y = x^3 - 20178727 of
x^3 + y^3 = 1729 of small height, and test whether 2R or R +- (known points) recovers P1, P2, P1 +- P2.
The BSD quotient of taxicab.py is 3/2 with c_3 = 2 (Kodaira III*, v_3(Delta) = 9), which predicts
index [E(Q) : <P1, P2>] = 2 and Sha = 1.

    python3 -I halfpoint.py      (~1 min)
"""
import sys
import os
from math import isqrt, gcd
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cslib import weier, to_weier, add_pts, canon_height  # noqa: E402

N = 1729
A6 = -20178727


def search(dmax=12, amax_fac=6000):
    found = []
    for d in range(1, dmax + 1):
        d2, d6 = d * d, d ** 6
        for a in range(272 * d2, amax_fac * d2):
            if gcd(a, d) != 1:
                continue
            t = 4 * (a ** 3 + A6 * d6) + d6
            if t < 0:
                continue
            r = isqrt(t)
            if r * r == t:
                for s in (r, -r):
                    if (s - d ** 3) % 2 == 0:
                        b = (s - d ** 3) // 2
                        found.append((Fraction(a, d2), Fraction(b, d ** 3)))
    return found


def main():
    a = weier(N)
    P1 = to_weier(N, 1, 12)
    P2 = to_weier(N, 9, 10)
    neg = lambda P: (P[0], -P[1])
    targets = {"P1": P1, "P2": P2, "P1+P2": add_pts(a, P1, P2), "P1-P2": add_pts(a, P1, neg(P2))}
    pts = search()
    print("points with x = a/d^2 on the minimal model, d <= 12, x < 6000:")
    for x, y in pts:
        if y < 0 and (x, -1 - y) in pts:
            pass
        Ps = (4 * x, 8 * y + 4)                     # to the short model
        h = canon_height(a, Ps, k=7)[0]
        tags = []
        D = add_pts(a, Ps, Ps)
        for nm, T in targets.items():
            if D == T or D == neg(T):
                tags.append("2R = %s%s" % ("" if D == T else "-", nm))
        print("  (%s, %s)  hhat ~ %.5f  %s" % (x, y, h, ", ".join(tags)))


if __name__ == "__main__":
    main()
