"""Task 2 (exact side) of docs/cube_family_probe.md, family (b) x^3 + y^3 = 2p, p = 5 (mod 9).

1. Symbolic (PARI, exact in Q(omega, 2^{1/3})): with A : y^2 = 4x^3 - 1, x = wp(z_p) for a p-torsion point, the
   nonzero 2-torsion h_j has wp(h_j) = e_j = omega^j e0, 4 e0^3 = 1, and wp(z + h_j) = e_j (x + 2e_j)/(x - e_j).
   The 2p-sum S_2p = sum_{c in (O/2p)^*} chi_2(c) chi_p(c)/(wp(c Omega/2p) - 1) is
       S_2p = sum_{c_p in F_{p^2}^*} chi_p(c_p) G(x),   G(x) = sum_j omega^j/(wp(z + h_j) - 1),
   and averaging over mu_3 (chi_p(omega) = omega^2 for p = 5 mod 9, omega for p = 2 mod 9):
       S_2p = sum_{b in ker chi_p} H(x_b),   H(x) = sum_k chi_p(omega)^k G(omega^k x).
   Output: the closed forms of H (found: 9 kappa x (7x^6+x^3+1)/(-x^9+57x^6-3x^3+1), kappa = 4^{1/3}, p = 5 mod 9).
2. Exact 3-adic valuations (Newton polygons of characteristic polynomials over the p-division polynomial of
   Y^2 = X^3 - 16, X = 4x) of: X^3 - 16, the numerator and denominator of H, H/kappa, and (X^3-16)/(X^3-64)
   (the summand of the mu_3-collapsed identity 9T = sum chi_D (X^3-16)/(X^3-64), X now 2p-torsion).
   Finding: every summand has v_3 = 1/2, while S_2p has v_3 = 1 (Lalg = 3 * unit): the first-digit termwise
   argument of the p, p^2 cases does NOT apply to 2p.
Run: /var/tmp/pari-venv/bin/python -I family_exact2p.py [p ...]   (default 5 11 23)
"""
import sys

import cypari2

pari = cypari2.Pari()
pari.allocatemem(4 * 10 ** 9)


def symbolic():
    pari('t = varlower("t")')
    for line in ['P = polredabs(nfsplitting(t^3-2))', 'nf = nfinit(P)',
                 'W = Mod(nfroots(nf, y^2+y+1)[1], P)', 'E = Mod(nfroots(nf, 4*y^3-1)[1], P)',
                 'G(X) = sum(j=0,2, W^j*(X - W^j*E)/((W^j*E-1)*X + 2*W^(2*j)*E^2 + W^j*E))',
                 'H(X, cw) = sum(k=0,2, cw^k*G(W^k*X))', 'H5 = H(x, W^2)', 'H2 = H(x, W)', 'K = 1/E']:
        pari(line)
    print("kappa := 1/e0, minpoly", pari('minpoly(K)'))
    c5 = pari('simplify(lift(H5 - 9*K*x*(7*x^6+x^3+1)/(-x^9+57*x^6-3*x^3+1)))')
    c2 = pari('simplify(lift(H2 - 9*K*x^2*(2*x^6-10*x^3-1)/(-x^9+57*x^6-3*x^3+1)))')
    print("p = 5 mod 9: H - 9 kappa x (7x^6 + x^3 + 1)/(-x^9 + 57x^6 - 3x^3 + 1) =", c5)
    print("p = 2 mod 9: H - 9 kappa x^2 (2x^6 - 10x^3 - 1)/(-x^9 + 57x^6 - 3x^3 + 1) =", c2)
    print("denominator over Q:", pari('factor(-x^9 + 57*x^6 - 3*x^3 + 1)'),
          "  (x^3 - 3x^2 - 3x - 1 = 0 <=> (x+1)/x = 2^{1/3}: poles at wp(z) with z + h_j 3-torsion)")


def vals(p):
    pari(f'Ep = ellinit([0,0,0,0,-16]); f = elldivpol(Ep, {p})')
    fac = pari('factor(f)')
    print(f"p = {p}: p-division polynomial of Y^2 = X^3 - 16, degree {pari('poldegree(f)')}, "
          f"factor degrees {[int(pari.poldegree(g)) for g in fac[0]]}")
    exprs = {
        "X^3-16": "X^3-16",
        "X^3-64": "X^3-64",
        "num 7u^2+u+1 (u=x^3)": "7*(X^3/64)^2 + X^3/64 + 1",
        "den -u^3+57u^2-3u+1": "-(X^3/64)^3 + 57*(X^3/64)^2 - 3*X^3/64 + 1",
        "H/kappa": "9*(X/4)*(7*(X^3/64)^2 + X^3/64 + 1)/(-(X^3/64)^3 + 57*(X^3/64)^2 - 3*X^3/64 + 1)",
        "H/kappa - 4x": "9*(X/4)*(7*(X^3/64)^2 + X^3/64 + 1)/(-(X^3/64)^3 + 57*(X^3/64)^2 - 3*X^3/64 + 1) - X",
    }
    for name, e in exprs.items():
        slopes = set()
        for g in fac[0]:
            pari.set_real_precision(38)
            cp = pari(f'charpoly(Mod(subst({e}, X, x), {pari.subst(g, "x", "x")}))'.replace('X', 'x'))
            nps = pari.newtonpoly(cp, 3)
            slopes |= {str(s) for s in nps}
        print(f"   v_3({name}) over all p-torsion X: {sorted(slopes)}")


def vals2p(p):
    pari(f'Ep = ellinit([0,0,0,0,-16]); g2p = elldivpol(Ep, {2*p}) / elldivpol(Ep, {p}) / (x^3 - 16)')
    fac = pari('factor(g2p)')
    print(f"2p = {2*p}: X-coordinates of the points of exact order 2p, degree {pari('poldegree(g2p)')}, "
          f"factor degrees {[int(pari.poldegree(g)) for g in fac[0]]}")
    for name, e in (("X^3-16", "x^3-16"), ("X^3-64", "x^3-64"), ("(X^3-16)/(X^3-64)", "(x^3-16)/(x^3-64)")):
        slopes = set()
        for g in fac[0]:
            slopes |= {str(t) for t in pari.newtonpoly(pari(f'charpoly(Mod({e}, {g}))'), 3)}
        print(f"   v_3({name}) over all points of order 2p: {sorted(slopes)}")


def main():
    ps = [int(a) for a in sys.argv[1:]] or [5, 11, 23]
    symbolic()
    for p in ps:
        vals(p)
        vals2p(p)


if __name__ == "__main__":
    main()
