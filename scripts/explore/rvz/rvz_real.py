"""Route T, M1, piece (b5): the REAL classes g = a + b omega, b = 0 (mod Q).

    python3 -I rvz_real.py          (~1 min)

(iii) Does the cube-family weight vanish on the real classes?  NO: chi is anticyclotomic, trivial on Z, so
      lam(a) = chi(u a) conj(u) = +-1 (u = +-1, u a = 1 mod 3) for every a prime to 3p, and the real-class
      contribution sum_a Re(lam(a)) J^tr_a is nonzero (~ 2(p-1) + 0.052).  (b5) is needed for x^3 + y^3 = p.
(ii)  J^tr_g = row0 + sum_{n != 0} rows, row0 = (2/(cQ)) pi cot(pi a/Q) (direct quadrature of the real row too),
      rows = (2/(cQ)) Re pi cot pi(z + n omega); and the Abel-regularised dual sum
      sum_{k>=1} 2 sin(2 pi k b) r^k -> cot(pi b) as r -> 1 (error O(1 - r)).
(i)   rotated rows (direction omega): J^tr_g = 2 Re(omega conj(J^c_h)), h = omega-bar g non-real, with the F0
      constant (1 - 2b) of BSDRVZ4 -- reproduces J^tr_g, but in the rotated q-expansion (needs E(omega z) = omega-bar E(z)
      to match IsEcal, not a termwise identity).
"""
import sys
import os
import cmath
from math import pi, sqrt, exp, fsum, sin, tan
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rvz_class import J_split, Ecal, reduce_rep, cx, S3, OMEGA  # noqa: E402
from rvzlib import chi_table  # noqa: E402

print("(iii) real classes: Re lam and their total contribution")
unitsW = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]


def wmul(u, v):
    return (u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0]-u[1]*v[1])


for p in [19, 37, 433]:
    chi = chi_table(p)
    Qm = 3*p
    for sign in (1, -1):
        def lamW(gx, gy):
            for u in unitsW:
                v = wmul(u, (gx, gy))
                if v[0] % 3 == 1 and v[1] % 3 == 0:
                    key = (v[0] % p, v[1] % p)
                    if key not in chi:
                        return (0, 0)
                    uc = (u[0]-u[1], -u[1])
                    return wmul([(1, 0), (0, 1), (-1, -1)][(sign*chi[key]) % 3], uc)
            return (0, 0)
        vals = {}
        for a in range(Qm):
            w = lamW(a, 0)
            if w != (0, 0):
                vals[a] = w
        tot = sum(vals[a][0]*(S3/pi)*Ecal(complex(((a+Qm//2) % Qm-Qm//2)/Qm, 0)).real for a in vals)
        print(p, sign, "nonzero real classes", len(vals), "distinct lam", set(vals.values()), "sum ReLam*J", tot)

print('(ii)/(i) row decompositions')


def cot(z):
    return 1 / cmath.tan(z)

def row0_direct(b, cQ):
    # int_0^oo sum_m Tr(Q(m+b)) e^{-c Q^2 (m+b)^2 t} dt, Tr = 2 Q (m+b); in s = cQ^2 t: (2/(cQ)) int_0^oo sum (m+b) e^{-s(m+b)^2} ds
    def th(s):
        if s > 0.5:
            return fsum((m + b) * exp(-s * (m + b) ** 2) for m in range(-60, 61))
        # Poisson: sum_m (m+b) e^{-s(m+b)^2} = sqrt(pi/s) * sum_k (pi k/s) sin(2 pi k b) e^{-pi^2 k^2/s}
        return sqrt(pi / s) * fsum(2 * (pi * k / s) * sin(2 * pi * k * b) * exp(-pi * pi * k * k / s) for k in range(1, 40))
    h = 0.005
    u = -10.0
    acc = []
    umax = __import__("math").log(60.0 / min(b, 1 - b) ** 2)
    while u < umax:
        s = exp(u)
        acc.append(s * th(s) * h)
        u += h
    return 2 / cQ * fsum(acc)

def abel_dual(b, alpha):
    # (1/N)-free form: sum_{k>=1} 2 sin(2 pi k b) r^k, r = e^{-alpha}; limit cot(pi b)
    r = exp(-alpha)
    u = r * cmath.exp(2j * pi * b)
    return (-1j * (u / (1 - u) - u.conjugate() / (1 - u.conjugate()))).real

for p in [19, 37, 433]:
    Qm = 3 * p
    N = 27 * p * p
    c = 2 * pi / sqrt(N)
    cQ = c * Qm
    worst_ii = worst_i = worst_r0 = 0.0
    for a in list(range(1, Qm))[:: max(1, Qm // 12)]:
        if a % 3 == 0 or a % p == 0:
            continue
        x, y = reduce_rep(a, 0, Qm)
        z = complex(x / Qm, 0)
        Jt = J_split(x, y, Qm, c, 'tr').real
        target = S3 / pi * Ecal(z).real
        row0 = 2 / cQ * pi * cot(pi * z).real
        rest = 2 / cQ * fsum((pi * cot(pi * (z + n * OMEGA))).real for n in range(-40, 41) if n != 0)
        worst_ii = max(worst_ii, abs(Jt - row0 - rest), abs(Jt - target))
        if p == 19:
            worst_r0 = max(worst_r0, abs(row0_direct(z.real % 1.0, cQ) - row0))
        # (i) rotated: h = omega^2 g = (-a) + (-a) omega  (omega^2 = -1 - omega)
        hx, hy = reduce_rep(-a, -a, Qm)
        zh = cx(hx, hy) / Qm
        bz = hy / Qm
        bb = bz % 1.0
        nshift = round(bb - bz)
        IF0 = -1j * pi * (1 - 2 * bb) / cQ
        rows = sum(pi * cot(pi * (zh + (n + nshift) * OMEGA)) + 1j * pi * (1 if n + bb > 0 else -1) for n in range(-40, 41))
        Jch = IF0 + rows / cQ
        Jrot = 2 * (OMEGA * Jch.conjugate()).real
        worst_i = max(worst_i, abs(Jrot - Jt))
    print("p=%d  (ii) |J - row0 - rest|,|J - target| <= %.1e   (i) rotated |J_rot - J| <= %.1e   row0 quadrature err %.1e" % (
        p, worst_ii, worst_i, worst_r0))

for b in [0.1, 1 / 57, 0.3]:
    print("Abel dual b=%.4f:" % b, [abs(abel_dual(b, al) - 1 / tan(pi * b)) for al in (1e-1, 1e-2, 1e-3, 1e-4)])
