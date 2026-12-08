"""Q1 of docs/cubesum_scoping.md: the rank-2 curve x^3 + y^3 = 1729.

    python3 -I taxicab.py          (~3-6 min, pure Python)

Prints: minimal model, conductor and root number (numerical FE), a_p check against exact point counts,
the points from 1^3 + 12^3 and 9^3 + 10^3, trivial torsion, an independence certificate by reduction
(the image of <P1, P2> in some E(F_q) is not cyclic), canonical heights and the regulator, the 3-isogeny
Selmer bound, L(1), L''(1) and the BSD quotient, and the head length a rigorous lower bound for L''(1)
would need (compared with the repo's rank-2 curve y^2 = x^3 - 1681x, conductor 53792).
"""
import sys
import os
import time
from math import gcd, pi, sqrt, exp
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cslib import (weier, to_weier, on_curve, minimal_model, invariants, check_ap, conductor_root,  # noqa: E402
                   an_list, Lderiv, G, real_period, canon_height, add_pts, ec_add_mod, ec_mul_mod,
                   count_points, primes_upto, rank_bound, factor)

N = 1729


def to_min(P):
    """Short model Y^2 = X^3 - 432 N^2 -> minimal model y^2 + y = x^3 + a6 (u = 2): X = 4x, Y = 8y + 4."""
    X, Y = P
    return (X / 4, (Y - 4) / 8)


def independence_certificate(a_short, pts, qmax=400):
    """Find a good prime q and a prime l such that the l-parts of the images of P1, P2 in E(F_q) generate a
    non-cyclic group. Since E(Q)_tors = 0, a relation aP1 + bP2 = 0 would make <P1, P2> cyclic."""
    a4, a6 = a_short[3], a_short[4]
    for q in primes_upto(qmax):
        if (6 * N) % q == 0:
            continue
        n = count_points(a_short, q)
        R = [(int(P[0].numerator * pow(P[0].denominator, -1, q) % q),
              int(P[1].numerator * pow(P[1].denominator, -1, q) % q)) for P in pts]
        for l, e in factor(n).items():
            if e < 2 or (q - 1) % l:
                continue
            m = n // l ** e
            S = [ec_mul_mod(m, P, a4, q) for P in R]
            # orders (powers of l)
            def order(P):
                k, Q = 1, P
                while Q is not None:
                    Q = ec_mul_mod(l, Q, a4, q)
                    k *= l
                return k
            o = [order(P) for P in S]
            big, small = (S[0], S[1]) if o[0] >= o[1] else (S[1], S[0])
            ob = max(o)
            mult = set()
            Q = None
            for j in range(ob):
                mult.add(Q)
                Q = ec_add_mod(Q, big, a4, q)
            if small not in mult:
                return q, n, l, o
    return None


def main():
    t0 = time.time()
    a = weier(N)
    mm, u = minimal_model(a)
    I = invariants(mm)
    print("E_1729: x^3 + y^3 = 1729  ~  Y^2 = X^3 - 432*1729^2 = X^3 %d" % a[4])
    print("minimal model [a1,a2,a3,a4,a6] =", list(mm), " (u = %d), Delta = %d = %s" % (u, I["disc"], factor(I["disc"])))
    print("a_p check vs exact point counts on the minimal model: %d primes <= 1500 ok" % check_ap(N, 1500))

    C, eps, defect, an = conductor_root(N)
    print("conductor (numerical FE among 3^e*1729^2, e=2..5): N = %d = 3^%d * 1729^2, root number %+d, FE defect %.1e"
          % (C, [e for e in range(2, 6) if 3 ** e * N * N == C][0], eps, defect))
    print("  (%d coefficients used, %.0fs)" % (len(an) - 1, time.time() - t0))

    # points
    raw = [(1, 12), (9, 10)]
    pts = [to_weier(N, x, y) for x, y in raw]
    for (x, y), P in zip(raw, pts):
        assert on_curve(a, P)
        Pm = to_min(P)
        assert on_curve(mm, Pm)
        print("  %d^3 + %d^3: short model (X,Y) = (%s, %s), minimal model (x,y) = (%s, %s)" % (x, y, P[0], P[1], Pm[0], Pm[1]))

    g = 0
    for q in primes_upto(200):
        if (6 * N) % q:
            g = gcd(g, count_points(a, q))
    print("torsion: gcd of #E(F_q), q <= 200 good = %d  => E(Q)_tors = 0" % g)

    cert = independence_certificate(a, pts)
    print("independence certificate: q = %d, #E(F_q) = %d = %s, l = %d, orders of l-parts %s, not cyclic"
          % (cert[0], cert[1], factor(cert[1]), cert[2], cert[3]))

    # heights
    P1, P2 = pts
    S = add_pts(a, P1, P2)
    D_ = add_pts(a, P1, (P2[0], -P2[1]))
    hs = {}
    for name, P in (("P1", P1), ("P2", P2), ("P1+P2", S), ("P1-P2", D_)):
        h, vals = canon_height(a, P, k=8)
        hs[name] = h
        print("  hhat(%s) ~ %.8f   (k=6,7,8: %s)" % (name, h, ", ".join("%.8f" % v for v in vals[-3:])))
    pair = (hs["P1+P2"] - hs["P1"] - hs["P2"]) / 2
    pair2 = (hs["P1"] + hs["P2"] - hs["P1-P2"]) / 2
    reg = hs["P1"] * hs["P2"] - pair * pair
    print("  <P1,P2> ~ %.6f (from P1-P2: %.6f);  Reg(P1,P2) ~ %.6f  (normalisation hhat = lim h(x(nP))/n^2)"
          % (pair, pair2, reg))

    rb = rank_bound(N)
    print("3-isogeny descent: #Sel(alpha, over K) = %d, #Sel(d, over Q) = %d  => rank <= %d + %d - 1 = %d; undecided %s"
          % (rb["selA"], rb["selB"], rb["sA"], rb["sB"], rb["bound"], rb["undecided"]))

    # L-values
    L0, n0 = Lderiv(an, C, 0)
    L2, n2 = Lderiv(an, C, 2)
    print("L(1) = %.3e (series, %d terms; should vanish),  L''(1) = %.10f (%d terms)" % (L0, n0, L2, n2))
    Om = real_period(N)
    tam = {7: 3, 13: 3, 19: 3}
    ratio = L2 / 2 / (Om * reg * 27)
    print("Omega(minimal) = %.12f; BSD: L''(1)/2! / (Omega Reg(P1,P2) c7 c13 c19) = %.6f" % (Om, ratio))
    print("  (= c_3 * Sha / index^2; c_7 = c_13 = c_19 = 3: Kodaira IV, D/p^2 a square mod p.  v_3(Delta) = 9 and"
          " f_3 = 3 give m_3 = 7 components (Ogg), type IV*, c_3 in {1, 3}; so c_3 = 3, Sha = 1, index 1 fits;"
          " halfpoint.py finds no point of height hhat/4)")

    # head length for a rigorous bound: crude tail with |a_n| <= d(n) sqrt(n) <= n
    beta = 2 * pi / sqrt(C)
    for name, cond, val in (("1729", C, L2), ("41 (1681x)", 53792, None)):
        b = 2 * pi / sqrt(cond)
        # find smallest M with 4 * sum_{n>M} G_2(b n) (|a_n|/n <= 1) < target
        target = 0.5 * (val if val else 1.0)
        tail = 0.0
        Mx = int(60 / b)
        tails = [0.0] * (Mx + 2)
        for n in range(Mx, 0, -1):
            tails[n] = tails[n + 1] + 4 * G(b * n, 2)
        M = next(m for m in range(1, Mx + 1) if tails[m + 1] < target)
        print("  crude head length (|a_n| <= n): curve %s, sqrt(N)/2pi = %.0f, head M = %d for tail < %.3f"
              % (name, sqrt(cond) / (2 * pi), M, target))
    print("done in %.0fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
