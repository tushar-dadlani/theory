"""Denominators of the torsion sum T_p (docs/rvz_scoping.md, section 4.4): Newton polygons of psi_p(12 + T).

    python3 -I rvz_newton.py [P ...]      (default 19 37; p = 37 takes ~1 min)

psi_p is the p-division polynomial of E_1 : Y^2 = X^3 - 432 (x-only, p odd, leading coefficient p, degree
d = (p^2 - 1)/2).  Its roots are X(c), c in E_1[p] - 0 mod +-.  The roots of g(T) = psi_p(12 + T) are T_c = X(c) - 12.

* Exact value: g(0) = psi_p(12) = +-2^{p^2-1} 3^{2(p^2-1)/3} (checked against the EDS in rvzlib), so
  prod_c (X(c) - 12) = +-72^{2d/3} / p.
* If the 2-adic (3-adic) Newton polygon of g is one segment, every root has v_2(T_c) = 2 (v_3(T_c) = 4/3) and
  v_p(T_c) = -1/d', so 1/(X(c) - 12) has denominator dividing 4 * 3^{4/3}, and 36 T_p is 2- and 3-integral:
  the per-term denominator bound the certificate needs (route T, lemma T4).
"""
import sys
from fractions import Fraction


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def psub(a, b):
    return padd(a, [-c for c in b])


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def division_polys(nmax, b=-432):
    """f_n with psi_n = f_n (n odd), psi_n = 2y f_n (n even), on y^2 = x^3 + b.  Returns list of coefficient lists."""
    F = [0] * (nmax + 3)
    F[0] = []
    F[1] = [1]
    F[2] = [1]                                       # psi_2 = 2y
    F[3] = [0, 12 * b, 0, 0, 3]                      # 3x^4 + 12 b x
    F[4] = [-8 * b * b, 0, 0, 20 * b, 0, 0, 1]       # psi_4 = 4y(x^6 + 20 b x^3 - 8 b^2) = 2y * 2(...)
    F[4] = [2 * c for c in F[4]]
    Y2 = [b, 0, 0, 1]                                # y^2
    Y4x16 = [16 * c for c in pmul(Y2, Y2)]           # (2y)^4 = 16 y^4
    for n in range(5, nmax + 1):
        m = n // 2
        if n % 2:
            # psi_{2m+1} = psi_{m+2} psi_m^3 - psi_{m-1} psi_{m+1}^3
            a = pmul(F[m + 2], pmul(F[m], pmul(F[m], F[m])))
            c = pmul(F[m - 1], pmul(F[m + 1], pmul(F[m + 1], F[m + 1])))
            if m % 2 == 0:       # m, m+2 even: psi_{m+2} psi_m^3 carries (2y)^4
                a = pmul(a, Y4x16)
            else:                # m-1, m+1 even
                c = pmul(c, Y4x16)
            F[n] = psub(a, c)
        else:
            # psi_{2m} = psi_m (psi_{m+2} psi_{m-1}^2 - psi_{m-2} psi_{m+1}^2) / (2y)
            a = pmul(F[m + 2], pmul(F[m - 1], F[m - 1]))
            c = pmul(F[m - 2], pmul(F[m + 1], F[m + 1]))
            # m even: psi_m, psi_{m+-2} carry 2y; m odd: psi_{m+-1} carry 2y. Either way one factor 2y survives
            # the division, so f_{2m} = f_m (f_{m+2} f_{m-1}^2 - f_{m-2} f_{m+1}^2).
            F[n] = pmul(F[m], psub(a, c))
        while F[n] and F[n][-1] == 0:
            F[n].pop()
    return F


def taylor_shift(c, s):
    """coefficients of g(T) = f(s + T)."""
    c = list(c)
    n = len(c)
    for i in range(n):
        for j in range(n - 2, i - 1, -1):
            c[j] += s * c[j + 1]
    return c


def val(n, q):
    if n == 0:
        return None
    k = 0
    while n % q == 0:
        n //= q
        k += 1
    return k


def single_segment(coeffs, q):
    d = len(coeffs) - 1
    v0, vd = val(coeffs[0], q), val(coeffs[d], q)
    bad = []
    for k in range(1, d):
        vk = val(coeffs[k], q)
        if vk is None:
            continue
        line = Fraction(v0) + Fraction(vd - v0, d) * k
        if vk < line:
            bad.append(k)
    return v0, vd, d, bad


def main():
    ps = [int(a) for a in sys.argv[1:]] or [19, 37]
    F = division_polys(max(ps))
    for p in ps:
        f = F[p]
        d = len(f) - 1
        assert d == (p * p - 1) // 2 and f[-1] == p, (d, f[-1])
        g = taylor_shift(f, 12)
        for q in (2, 3, p):
            v0, vd, dd, bad = single_segment(g, q)
            print("p = %d  q = %d: v_q(psi_p(12)) = %s, v_q(lead) = %s, degree %d, slope %s, one segment: %s"
                  % (p, q, v0, vd, dd, Fraction(v0 - vd, dd), "yes" if not bad else "NO (%d bad)" % len(bad)))


if __name__ == "__main__":
    main()
