"""Numerical checks for the Galois/integrality packaging (RVZGal*, route T, T3 + T4 packaging).

* X(1/3) = 12 for X = 4 wp_O / Omega_1^2, i.e. u^2 = 4/Omega_1^2, and then u^6 g3(O) = 1728 (checked below);
  the other two choices of u^2 (times a cube root of unity) give X(1/3) = 12 omega^{+-1}.  The Lean theorem
  (RVZGal5.Tp_cube_int) holds for every u with u^6 g3(O) = 1728.
* 12 s = 4 * 3^{4/3} (s = 3^{1/3}), 5184 = 12^3 * 3.
* 5184 T_p^3 is (numerically) an integer, for every cubic character chi (j -> chi^j, j = 1, 2) and also for
  the trivial-on-units extension check (chi = 0 on non-units).
"""
import cmath
from math import pi, sqrt
import rvzlib as R

print("12*3^(1/3) =", 12 * 3 ** (1 / 3), " 4*3^(4/3) =", 4 * 3 ** (4 / 3), " 12^3*3 =", 12 ** 3 * 3)
w13 = R.wp_O(1 / 3)
print("4 wp(1/3)/Omega1^2 =", 4 * w13 / R.OMEGA1 ** 2)
# g3(O) from wp' ^2 = 4 wp^3 - g3 at z = 1/3
d13 = R.wpd_O(1 / 3)
g3 = 4 * w13 ** 3 - d13 ** 2
u2 = 4 / R.OMEGA1 ** 2
print("g3(O) =", g3, "  u^6 g3 =", u2 ** 3 * g3)
for p in [7, 13, 19, 31, 37]:
    chi = R.chi_table(p)
    for e in (1, 2):
        ch = {k: (e * j) % 3 for k, j in chi.items()}
        T = R.torsion_sum_complex(p, ch)
        v = 5184 * T ** 3
        print(p, e, "T =", T, " 5184 T^3 =", v)
