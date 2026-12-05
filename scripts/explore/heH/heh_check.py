r"""heH at high precision: compare C2's table eT(v) = cN * L_g(beta(v)) with H-values at shifted torsion points.

    python3 -I heh_check.py [dps] [p ...]          (default: dps 60, p = 17 41 73 89 97; all nonzero labels,
                                                   both roots r of r^2 = -1 mod p)

eT is computed through the closed form LgC(P,r,s) = (1/M) conj(Hs((r+si)/M)) (checked against the Lean
definition of LgC in heh_lgc_def.py), Hs by its theta form (= the split series, ell_link; checked here at
random points).  Phihat = p * eLab(0,0) (Lean theorem p_mul_L00).

For every nonzero label v = (x, y) with beta = dlU + i dlV (mod p), t = (2+2i)^{-1} mod p, it reports the
max over v of |eT(v) - F(v)| for the candidate forms

  A   Hs(z2 + beta/p) / varpi                     the literal heH  (= Hs(z2 + wpt v) * vi)
  B   Hs(z2 + t conj(beta)/p) / varpi             the corrected heH (= Hs(z2 + wpt(tau v)) * vi)
  B'  Hs(conj(beta)/g) * vi, beta = b1 + b2 i the dlB lift, g = (2+2i)p   (exact form: z2 + wpt' = conj(beta)/g)
  C   i conj(Hs(z2 + t beta/p)) / varpi           equivalent to B by Hs(conj z) = conj Hs(z), Hs(iz) = -i Hs(z)
  D.. other sign/conjugation/factor variants (all fail)

and the orbit form actually consumed by orbHyp_of_cx / OrbHyp:

  ORB(w)   sum_{j<4} eT(sigma^j v) = 2(1+i)(X^2-1)/(X^2+1),  X = X(w)
           with w = wpt(tau v) (corrected) and w = wpt(v) (literal).
"""
import sys
import os
import random
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from heh_common import (mp, mpc, mpf, I, conj, set_dps, Hth, Hsplit, X, roots_r, dlU, dlV, dlB, wpt, sigma,
                        tau, Table)
import mpmath


def gmul(p, a, b):
    """(a1 + a2 i)(b1 + b2 i) mod p, Gaussian residues as pairs."""
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def main():
    args = sys.argv[1:]
    dps = int(args[0]) if args else 60
    ps = [int(a) for a in args[1:]] or [17, 41, 73, 89, 97]
    set_dps(dps)
    tol = mpf(10) ** (-(dps - 8))
    print(f"working precision {dps} digits; 'holds' means max error < 1e-{dps - 8}")

    random.seed(1)
    lk = max(abs(Hth(z) - Hsplit(z)) for z in
             [mpc(random.uniform(-.5, .5), random.uniform(-.5, .5)) for _ in range(3)])
    print(f"ell_link check (theta form vs split series, 3 random points): max err {mpmath.nstr(lk, 3)}")

    for p in ps:
        assert p % 8 == 1
        inv8 = pow(8, -1, p)
        t = ((2 * inv8) % p, (-2 * inv8) % p)        # (2+2i)^{-1} = (2-2i)/8 mod p
        assert gmul(p, t, (2, 2)) == (1, 0)
        for r in roots_r(p):
            t0 = time.time()
            T = Table(p, r)
            vp = 2 * T.h / (1 + I)
            if p == ps[0] and r == roots_r(p)[0]:
                print(f"constants: Phihat = {mpmath.nstr(T.Phi, 25)}  h = Hs(z2) = {mpmath.nstr(T.h, 25)}")
                print(f"           varpi = 2h/(1+i) = {mpmath.nstr(vp, 25)} (lemniscate constant 2.62205755429...)")
                print(f"           4*Phihat - varpi = {mpmath.nstr(4 * T.Phi - vp, 3)};  X(z2) = {mpmath.nstr(X(T.z2), 10)}")
            cand = {
                "A  Hs(z2+b/p)": lambda b: T.Hz(mpc(*b) / p) / vp,
                "B  Hs(z2+t*conj(b)/p)": lambda b: T.Hz(mpc(*gmul(p, t, (b[0], -b[1]))) / p) / vp,
                "B' Hs(conj(beta)/g)": None,
                "C  i*conj Hs(z2+t*b/p)": lambda b: I * conj(T.Hz(mpc(*gmul(p, t, b)) / p)) / vp,
                "D1 Hs(z2+conj(b)/p)": lambda b: T.Hz(mpc(b[0], -b[1]) / p) / vp,
                "D2 Hs(z2+t*b/p)": lambda b: T.Hz(mpc(*gmul(p, t, b)) / p) / vp,
                "D3 Hs(z2-b/p)": lambda b: T.Hz(-mpc(*b) / p) / vp,
                "D4 i*conj Hs(z2+b/p)": lambda b: I * conj(T.Hz(mpc(*b) / p)) / vp,
                "D5 Hs(-z2+b/p)": lambda b: T.H(-T.z2 + mpc(*b) / p) / vp,
            }
            err = {k: mpf(0) for k in cand}
            n = 0
            orbC = orbL = mpf(0)
            for x in range(p):
                for y in range(p):
                    if x == 0 and y == 0:
                        continue
                    n += 1
                    e = T.eT(x, y)
                    b = (dlU(p, x, y), dlV(p, r, x, y))
                    b1, b2 = dlB(p, r, x, y)
                    cand["B' Hs(conj(beta)/g)"] = lambda b: T.H(mpc(b1, -b2) / (mpc(2, 2) * p)) * T.vi
                    for k, F in cand.items():
                        if k[0] in "AB" or err[k] < 1 or n < 40:   # stop evaluating failed variants early
                            err[k] = max(err[k], abs(e - F(b)))
                    # B in Lean terms: Hs(z2 + wpt(tau v)) * vi
                    if n < 40:
                        assert abs(T.Hz(wpt(p, r, *tau(p, r, x, y))) * T.vi - cand["B  Hs(z2+t*conj(b)/p)"](b)) < tol
                    # orbit form, one representative per orbit is enough but all are cheap
                    S = sum(T.eT(*sigma(p, r, x, y, j)) for j in range(4))
                    for which, w in (("C", wpt(p, r, *tau(p, r, x, y))), ("L", wpt(p, r, x, y))):
                        Xw = X(w)
                        rhs = 2 * (1 + I) * (Xw ** 2 - 1) / (Xw ** 2 + 1)
                        if which == "C":
                            orbC = max(orbC, abs(S - rhs))
                        else:
                            orbL = max(orbL, abs(S - rhs))
            print(f"\np = {p}, r = {r}: {n} nonzero labels, {time.time() - t0:.0f}s")
            for k in cand:
                st = "holds" if err[k] < tol else "FAILS"
                print(f"   {k:28s} max|eT - F| = {mpmath.nstr(err[k], 3):>10s}   {st}")
            print(f"   ORB with X(wpt(tau v)) (corrected)  max err = {mpmath.nstr(orbC, 3):>10s}   "
                  f"{'holds' if orbC < tol else 'FAILS'}")
            print(f"   ORB with X(wpt v)      (literal)    max err = {mpmath.nstr(orbL, 3):>10s}   "
                  f"{'holds' if orbL < tol else 'FAILS'}")


if __name__ == "__main__":
    main()
