"""Route T, milestone M1 (T1a): normalisation check of the class-wise Hecke trick at s = 1.

    python3 -I rvz_class.py [P ...]        (default: 19 37 73 109; ~1 min)

Conventions (repo, `BSDCubeFE4.scC`, `BSDeMellin3.LamPE`):
  N = 27 p^2, Q = 3p, ell = (1/2) log(N/32), c = 2 pi / sqrt N,
  Psi(u) = Phi_a(u - ell) = sum_n a_n exp(-c n e^u),   Lambda(1) = LamPE(1) = 2 int_0^oo e^u Psi(u) du
         = int_0^oo theta(t) dt = (sqrt N / 2 pi) L(E_p, 1)       (theta(t) = sum a_n e^{-c n t}).

Class thetas (g in O = Z[omega], class mod Q; z = x + y omega has N z = x^2 - xy + y^2, Tr z = 2x - y):
  Theta^c_g(t) = sum_{z = g (Q)} conj(z) e^{-c N(z) t}          (complex weight)
  Theta^tr_g(t) = sum_{z = g (Q)} Tr(z) e^{-c N(z) t}            (integer weight = the repo's tables)
  J_g = int_0^oo Theta_g(t) dt : absolutely convergent, because the 2-d Poisson dual of Theta_g carries the factor
        conj(beta) (resp. beta + conj beta), which kills the beta = 0 term (so Theta_g(t) is O(e^{-C/t}) at t -> 0).

  Exact split at t0 (2-d Poisson on (0, t0), L* = (2i/(sqrt3 Q)) O):
     J^c_g = sum_{z = g} conj(z) e^{-cNz t0}/(cNz) + (-i/(c vol L)) sum_{beta != 0} e(Re(beta conj g)) e^{-pi^2|beta|^2/(c t0)}/beta

Checked here:
  (1) the Hecke table: a_n = sum_{alpha = 1 (3), N alpha = n} chi^s(alpha) conj(alpha)  for one s in {+1, -1}
      (Re of it; reports which s and which w0 convention matches cslib's a_n of x^3 + y^3 = p);
  (2) per class:  J^c_g  = (sqrt3 / 2 pi) E(g/Q),   J^tr_g = (sqrt3 / pi) Re E(g/Q),
      E(z) = (2 pi/sqrt3)(z - zbar) + pi cot(pi z) + 4 pi sum_{n>=1} q^n/(1 - q^n) sin(2 pi n z),  q = e^{2 pi i omega},
      z the representative of g/Q with |Im z| < sqrt3/4  (the q-series needs |Im z| < sqrt3/2);
  (3) aggregate: Lambda(1) = (sqrt3 / 2 pi) sum_{x in (O/p)^*} chi^s(x) E(x~/3p),  x~ = x (p), x~ = 1 (3)
      (kappa' = sqrt3/(2 pi), independent of p);  and in the repo's real form
      Lambda(1) = (1/6) sum_{g in (O/Q)^*} Re(lam(g)) J^tr_g  ... reported as the unit-orbit identity
      sum_u Re(conj(u) a) Re(conj(u) b) = 3 Re(a conj b) check;
  (4) the row decomposition behind the proof (rows z + n omega + m, Poisson in m, then int dt):
      k = 0 part:  int F0 = -i pi (1 - 2b)/(cQ),  b = omega-coordinate of z reduced to (0, 1)   [Hurwitz zeta(0, b)]
      k != 0 part: int F# = (1/(cQ)) sum_n [pi cot pi(z + n omega) + i pi sgn(n + b)]        [absolutely convergent]
      and J^c_g = int F0 + int F#  (checked numerically, F0 integrated by a 1-d Poisson split).
"""
import sys
import os
import cmath
from math import pi, sqrt, exp, fsum

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rvzlib import OMEGA, Q as QQ, chi_table, E1star_ab, L_central  # noqa: E402

S3 = sqrt(3)


def cx(x, y):
    """x + y omega as a complex number."""
    return complex(x - 0.5 * y, S3 / 2 * y)


def Ecal(z, terms=40):
    """The explicit Eisenstein-type value E(z) (valid for |Im z| < sqrt3/2, z not in Z)."""
    s = (2 * pi / S3) * (z - z.conjugate()) + pi / cmath.tan(pi * z)
    qn = 1.0
    for n in range(1, terms + 1):
        qn *= QQ
        s += 4 * pi * qn / (1 - qn) * cmath.sin(2 * pi * n * z)
    return s


def reduce_rep(gx, gy, Qm):
    """Representative (x, y) of g mod Q with x/Q in [-1/2, 1/2), y/Q in [-1/2, 1/2)."""
    x = (gx + Qm // 2) % Qm - Qm // 2
    y = (gy + Qm // 2) % Qm - Qm // 2
    return x, y


def J_split(gx, gy, Qm, c, weight, R=None):
    """J_g = int_0^oo Theta_g(t) dt by the exact split at t0 (see module doc).  weight: 'c' or 'tr'."""
    t0 = 1.0 / (c * Qm * Qm)          # s = c Q^2 t = 1 at the split
    vol = Qm * Qm * S3 / 2
    if R is None:
        R = 9
    direct = []
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            x, y = gx + Qm * m, gy + Qm * n
            Nz = x * x - x * y + y * y
            if Nz == 0:
                continue
            z = cx(x, y)
            w = z.conjugate() if weight == 'c' else complex(2 * x - y, 0)
            direct.append(w * exp(-c * Nz * t0) / (c * Nz))
    g = cx(gx, gy)
    dual = []
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            if m == 0 and n == 0:
                continue
            beta = (2j / (S3 * Qm)) * cx(m, n)
            ph = cmath.exp(2j * pi * (beta * g.conjugate()).real)
            dec = exp(-pi * pi * abs(beta) ** 2 / (c * t0))
            if weight == 'c':
                dual.append(-1j / (c * vol) * ph * dec / beta)
            else:   # Tr z = z + conj z : the conj z part as above, the z part has the transform with beta-bar -> beta
                dual.append(-1j / (c * vol) * ph * dec * (1 / beta + 1 / beta.conjugate()))
    tot = complex(fsum(v.real for v in direct + dual), fsum(v.imag for v in direct + dual))
    return tot


def F0_integral(b, cQ):
    """int_0^oo F0 dt, F0(t) = -i Q sqrt(pi/s) sum_n y_n e^{-s y_n^2}, y_n = (sqrt3/2)(n + b), s = c Q^2 t.
    In s:  (-i/(cQ)) sqrt(pi) int_0^oo s^{-1/2} sum_n y_n e^{-s y_n^2} ds, split at s = 1 with 1-d Poisson in n:
      sum_n y e^{-s y^2} = (a s)^{-3/2} sqrt(pi) * (pi/ a^{1/2})... computed numerically below by direct
      quadrature in u = log s with the Poisson dual for s < 1."""
    a = 0.75   # y_n^2 = a (n + b)^2

    def theta_odd(s):   # sum_n y_n e^{-s y_n^2}
        if s >= 0.3:
            return fsum((S3 / 2) * (n + b) * exp(-s * a * (n + b) ** 2) for n in range(-60, 61))
        # Poisson: sum_n (n+b) e^{-A (n+b)^2} = sum_k (pi/A)^{1/2} (pi k / A) sin(2 pi k b) e^{-pi^2 k^2 / A} * 2 / 2 ...
        A = s * a
        tot = fsum(2 * (pi / A) ** 0.5 * (pi * k / A) * cmath.sin(2 * pi * k * b).real * exp(-pi * pi * k * k / A)
                   for k in range(1, 40))
        return (S3 / 2) * tot
    # trapezoid in u = log s
    h = 0.01
    acc = []
    u = -12.0
    while u < 8.0:
        s = exp(u)
        acc.append(s ** 0.5 * theta_odd(s) * h)   # s^{-1/2} ds = s^{1/2} du
        u += h
    I = fsum(acc)
    return -1j / cQ * sqrt(pi) * I


def hecke_table_check(p, chi, an, nmax=200):
    """Which (sign) gives a_n = Re sum_{alpha = 1 (3), N alpha = n} chi(alpha)^sign conj(alpha)."""
    om = [1, OMEGA, OMEGA.conjugate()]
    best = {}
    for sign in (1, -1):
        err = 0.0
        for nn in range(1, nmax + 1):
            tot = 0j
            r = int(2 * sqrt(nn)) + 2
            for x in range(-r, r + 1):
                for y in range(-r, r + 1):
                    if x * x - x * y + y * y != nn or x % 3 != 1 or y % 3 != 0:
                        continue
                    if (x % p, y % p) not in chi:
                        continue
                    tot += om[(sign * chi[(x % p, y % p)]) % 3] * cx(x, y).conjugate()
            err = max(err, abs(tot - an[nn]))
        best[sign] = err
    return best


def main():
    ps = [int(a) for a in sys.argv[1:]] or [19, 37, 73, 109]
    from cslib import an_list
    print("kappa' = sqrt3/(2 pi) = %.15f" % (S3 / (2 * pi)))
    for p in ps:
        N = 27 * p * p
        Qm = 3 * p
        c = 2 * pi / sqrt(N)
        chi = chi_table(p)
        M = int(45 * sqrt(N) / (2 * pi)) + 2
        an = an_list(p, M)
        tab = hecke_table_check(p, chi, an)
        sign = min(tab, key=tab.get)
        # Lambda(1) in the repo normalisation
        lam1 = 2 * fsum(an[n] / (c * n) * exp(-c * n) for n in range(1, M + 1) if an[n])
        L1 = L_central(p, N)
        # (2) per class, on a sample
        om = [1, OMEGA, OMEGA.conjugate()]
        e_c = e_tr = e_E = 0.0
        sample = [(gx, gy) for gx in range(0, Qm, max(1, Qm // 7)) for gy in range(0, Qm, max(1, Qm // 5))
                  if (gx, gy) != (0, 0)]
        for (gx, gy) in sample:
            x, y = reduce_rep(gx, gy, Qm)
            z = cx(x, y) / Qm
            if abs(z.imag) < 1e-12 and abs(z.real) < 1e-12:
                continue
            Jc = J_split(x, y, Qm, c, 'c')
            Jt = J_split(x, y, Qm, c, 'tr')
            E = Ecal(z)
            e_c = max(e_c, abs(Jc - S3 / (2 * pi) * E))
            e_tr = max(e_tr, abs(Jt - S3 / pi * E.real))
            e_E = max(e_E, abs(E - E1star_ab(x / Qm, y / Qm)))
        # (3) aggregate with x~ = 1 (3), x~ = x (p), reduced representative mod 3p
        inv3 = pow(3, p - 2, p)
        terms = []
        for (a, b), j in chi.items():
            ya, yb = (a - 1) * inv3 % p, b * inv3 % p
            xt, yt = 1 + 3 * ya, 3 * yb                      # x~ = 1 + 3 y, class mod 3p
            xr, yr = reduce_rep(xt, yt, Qm)
            terms.append(om[(sign * j) % 3] * Ecal(cx(xr, yr) / Qm))
        agg = S3 / (2 * pi) * complex(fsum(t.real for t in terms), fsum(t.imag for t in terms))
        # (5) the Lean-native form: lam(z) = chi(u z) * conj(u) (u z = 1 mod 3), 6 a_n = sum_{N z = n} (lam z).re Tr z
        #     (ZW coordinate .re, as in `circ m (fun z => (lam z).re * trW z)`), and
        #     Lambda(1) = (1/6) sum_{g mod Q} (lam g).re * J^tr_g = (1/6) sum_g (lam g).re (sqrt3/pi) Re E(g/Q).
        lam_terms, an6_ok = [], True
        unitsW = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]

        def wmul(u, v):
            return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])

        def lamW(gx, gy):
            for u in unitsW:
                v = wmul(u, (gx, gy))
                if v[0] % 3 == 1 and v[1] % 3 == 0:
                    key = (v[0] % p, v[1] % p)
                    if key not in chi:
                        return (0, 0)
                    uc = (u[0] - u[1], -u[1])
                    return wmul([(1, 0), (0, 1), (-1, -1)][(sign * chi[key]) % 3], uc)
            return (0, 0)
        for nn in range(1, 60):
            r = int(2 * sqrt(nn)) + 2
            s6 = sum(lamW(x, y)[0] * (2 * x - y) for x in range(-r, r + 1) for y in range(-r, r + 1)
                     if x * x - x * y + y * y == nn)
            an6_ok = an6_ok and s6 == 6 * an[nn]
        for gx in range(Qm):
            for gy in range(Qm):
                w = lamW(gx, gy)[0]
                if w:
                    xr, yr = reduce_rep(gx, gy, Qm)
                    lam_terms.append(w * (S3 / pi) * Ecal(cx(xr, yr) / Qm).real)
        agg_lean = fsum(lam_terms) / 6
        # (4) row decomposition on one class with b in (0, 1)
        gx, gy = 1, 3 * ((p + 1) // 4 % p) + 3       # some x~ = 1 (3) with nonzero omega-coordinate
        x, y = reduce_rep(gx, gy, Qm)
        z = cx(x, y) / Qm
        bz = y / Qm
        bb = bz % 1.0
        nshift = round(bb - bz)   # z + nshift*omega has omega-coordinate bb
        cQ = c * Qm
        IF0 = F0_integral(bb, cQ)
        rows = fsum((pi / cmath.tan(pi * (z + (n + nshift) * OMEGA)) + 1j * pi * (1 if n + bb > 0 else -1)).real
                    for n in range(-30, 31)) + 1j * fsum((pi / cmath.tan(pi * (z + (n + nshift) * OMEGA))
                                                          + 1j * pi * (1 if n + bb > 0 else -1)).imag for n in range(-30, 31))
        IFs = rows / cQ
        Jc = J_split(x, y, Qm, c, 'c')
        print("p=%-4d sign=%+d (table err %.1e / %.1e)  |Lam(1) - sqrtN/2pi L| = %.1e  Lam(1) = %+.12e" % (
            p, sign, tab[1], tab[-1], abs(lam1 - sqrt(N) / (2 * pi) * L1), lam1))
        print("       per class (%d classes): |J^c - k'E| = %.1e  |J^tr - 2k' Re E| = %.1e  |E - E1*| = %.1e" % (
            len(sample), e_c, e_tr, e_E))
        print("       aggregate: |Lam(1) - k' sum chi E| = %.1e   (imag part of sum %.1e)" % (abs(agg - lam1), agg.imag))
        print("       Lean form: 6 a_n = circ (lam.re * Tr): %s   |Lam(1) - (1/6) sum_g (lam g).re (sqrt3/pi) Re E| = %.1e" % (
            an6_ok, abs(agg_lean - lam1)))
        print("       rows (b = %.4f): |int F0 + (i pi (1-2b))/cQ| = %.1e  |J^c - int F0 - int F#| = %.1e" % (
            bb, abs(IF0 + 1j * pi * (1 - 2 * bb) / cQ), abs(Jc - IF0 - IFs)))
        sys.stdout.flush()
    # unit-orbit identity used for the real (Tr-weight) form
    import random
    random.seed(1)
    a, b = complex(random.random(), random.random()), complex(random.random(), random.random())
    units = [cmath.exp(1j * pi * k / 3) for k in range(6)]
    lhs = sum((u.conjugate() * a).real * (u.conjugate() * b).real for u in units)
    print("unit orbit: sum_u Re(ubar a) Re(ubar b) - 3 Re(a bbar) = %.1e" % abs(lhs - 3 * (a * b.conjugate()).real))


if __name__ == "__main__":
    main()
