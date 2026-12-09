"""Route T, M4: the gap theta_p for the L-bound certificate (rvz_u_theta.md).

In the repo's normalisation Lam_p(1) = LamPE (scC p) 1 a_n (1) = 2 sum a_n/(c n) e^{-c n}, c = 2 pi/sqrt(27 p^2)
(rvz_cube_inst.py), i.e. Lam_p(1) = sqrt(27 p^2)/(2 pi) L(E_p, 1).  With (T) of rvz_scoping.md §1.3,
L(E_p, 1) = (6 Omega_1/p) T_p, so Lam_p(1) = kappa T_p, kappa = 9 sqrt3 Omega_1/pi, independent of p.
5184 T_p^3 in Z gives |T_p| >= 5184^{-1/3} unless T_p = 0, hence |Lam_p(1)| >= theta = kappa/5184^{1/3}.

Checks kappa at the rank-0 primes p = 73, 109 (= 1 mod 9), and that Lam_p(1) ~ 0 at the eight rank-2 primes.
Run: python3 -I rvz_u_theta.py
"""
import os
import sys
from math import pi, sqrt, exp, fsum

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "cubesum"))
sys.path.append("/shared/repos/theory/scripts/explore/rvz")
sys.path.append("/shared/repos/theory/scripts/explore/cubesum")
import rvzlib  # noqa: E402
from cslib import an_list  # noqa: E402

kappa = 9 * sqrt(3) * rvzlib.OMEGA1 / pi
theta = kappa / 5184 ** (1 / 3)
print(f"kappa = 9 sqrt3 Omega_1/pi = {kappa:.15f}")
print(f"theta = kappa/5184^(1/3)   = {theta:.15f}   theta/10 = {theta / 10:.6f}   delta = 1/20")
for p in [73, 109, 19, 37, 127, 163, 271, 379, 397, 433]:
    N = 27 * p * p
    c = 2 * pi / sqrt(N)
    M = int(40 / c) + 5
    an = an_list(p, M)
    lam = 2 * fsum(an[n] / (c * n) * exp(-c * n) for n in range(1, M + 1) if an[n])
    L = 2 * fsum(an[n] / n * exp(-c * n) for n in range(1, M + 1) if an[n])
    T = rvzlib.torsion_sum_complex(p) if p in (73, 109, 19, 37) else None
    line = f"p={p:4d}  Lam_p(1) = {lam: .6e}  L(E_p,1) = {L: .6e}"
    if T is not None:
        line += f"  T_p = {T.real: .10f}  5184 T^3 = {5184 * T.real ** 3: .4f}"
        if abs(T) > 1e-6:
            line += f"  Lam/T = {lam / T.real:.12f}"
    print(line)
