"""Numerical reproduction of the Rodriguez Villegas-Zagier formulas (docs/rvz_scoping.md, sections 1-2).

    python3 -I rvz_reproduce.py [PMAX]      (default 500; ~1 min)

For every prime p = 1 (mod 9) below PMAX:
  L      L(E_p, 1) from the Dirichlet series (../cubesum/cslib, Cremona's G_0 series, conductor 27 p^2);
  S_p    = L p^{1/3} / (9 Omega_1)   (RVZ normalisation: L(E_p, 1) = 9 S_p Omega_p, Omega_p = Omega_1 / p^{1/3});
  dH     |L - (1/3p) sum_{x in (O/p)^*} chi(x) E_1^*(x~/3p)|           (Hecke-Damerell, (p-1)^2 terms);
  dR     |S_p - (p^{1/3}/27) sum_{u in A} chi(u) mu_p(u)|               (RVZ Theorem 1 shape, p - 1 CM points):
             mu_p(1) = Theta(p omega)/Theta(omega), mu_p(omega - k) = Theta((omega - k)/p) / (p Theta(omega)),
             Theta = theta series of the A_2 lattice;
  dT     |S_p - 2 T_p / (3 p^{2/3})|,  T_p = sum_x chi(x) / (X(x P_1) - 12)   (p-torsion of Y^2 = X^3 - 432);
  L2     L(E_{p^2}, 1) from the same Hecke sum with chi-bar;
  cong   27 S_p = -3^{(p-1)/3} ((p-1)/3)!^2 B_{(p-1)/9}^2 (mod p), B_k = a_{3k}(0) (RVZ third answer).
"""
import sys
import os
import time
from math import factorial, sqrt, pi

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rvzlib import (OMEGA1, OMEGA, primes_upto, chi_table, hecke_sum, ring_class_sum, torsion_sum_complex,  # noqa
                    Theta, L_central, rvz_a0_mod, rvz_a)


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    th = Theta(OMEGA)
    print("check: pi Theta(omega) / (sqrt3 Omega_1) = %.15f  (= 1: E_1^*(1/3; O) = Omega_1)" % (pi * th.real / (sqrt(3) * OMEGA1)))
    B = [rvz_a(30)[3 * k][0] for k in range(4)]
    print("B_k = a_{3k}(0):", B, "(RVZ table: 1, -2, -152, -6848)")
    print("%-5s %-22s %-4s %-9s %-9s %-9s %-9s %-20s %s" % ("p", "L(E_p,1)", "S_p", "S-res", "dH", "dR", "dT", "L(E_p^2,1)", "cong"))
    for p in primes_upto(PMAX):
        if p % 9 != 1:
            continue
        t0 = time.time()
        L = L_central(p, 27 * p * p)
        Sr = L * p ** (1 / 3) / (9 * OMEGA1)
        S = round(Sr)
        chi = chi_table(p)
        H = hecke_sum(p, -1, chi)
        H2 = hecke_sum(p, 1, chi)
        R = ring_class_sum(p, chi)
        T = torsion_sum_complex(p, chi)
        dH = abs(H - L)
        dR = abs(R * p ** (1 / 3) / (9 * OMEGA1) - S)   # ring_class_sum returns L; this is |S(ring form) - S_p|
        dT = abs(2 * T / (3 * p ** (2 / 3)) - S)
        n = (p - 1) // 3
        b = rvz_a0_mod(n, p)
        f = factorial(n) % p
        cong = (27 * S + pow(3, n, p) * f * f * b * b) % p == 0
        print("%-5d %-22.15e %-4d %-9.1e %-9.1e %-9.1e %-9.1e %-20.12e %s" % (
            p, L, S, abs(Sr - S), dH, dR, dT, H2.real, "ok" if cong else "FAIL"))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
