"""Blocker B1 (docs/paircong_consolidation.md, Q1): route C's coordinate x0 is ramified at 2; the good
coordinate u = (1 - D x0^2)/4 = X^2 - iX is etale.  Exact.

E : y^2 = x^3 - x (route C), psi_p its p-division polynomial in x (degree (p^2-1)/2, lc p, even).
E_D : y^2 = x^3 - D x, D = 1+2i, good model X (x_D = 2iX + 1), x_D^2 = D x0^2.

Checks, per p:
  X0a  F_x = psi_p / p  is  (x+1)^N  mod (1+i)   (N = (p^2-1)/2): all x0-values are congruent mod (1+i).
  X0b  (1+i)-adic Newton polygon of F_x(z + i): a single segment of slope 3/2, i.e. EVERY root has
       v_{1+i}(x0 - i) = 3/2.  A half-integral valuation: every root generates a RAMIFIED extension of
       Q_2(i) (e >= 2).  So no polynomial in x0 is separable mod (1+i) on a generator of K(x0), and
       `hsep` (which implies etale) fails for x0 and for every other generator of K(x0).
  X0c  route C's ladder denominators at x0: Psi_beta(x0) is never a unit at 2 (beta not in mu4):
       valuation recursion along EllMulAlg.emMul (exact integers), reported as max/mean over a, b < p.
       So D_h(x0) = Phi^2 + Psi^2 has v_2 = 2 d + 3/2 > 0: `HeckeC3TorBridge.hden` (D_h(T) a unit in A)
       is unsatisfiable at any 2-adic place, and in Z[i]/2^k the cancellations of D_h would need
       k > v_2(Den^2) (exponential in p).
  U1   good model: psi_p^good(X) over Z[i] (x-only EDS, no division) has lc p; F_X = psi/p reduces to
       psibar_p of Ybar: Y^2 + Y = X^3 + X^2 (cross-check with pa2_goodmodel.ebar_divpolys).
  U2   F_X(X) = F_u(X^2 - iX) exactly (the [i]-quotient), F_u monic over Z[i]/2^K, deg (p^2-1)/4.
  U3   F_u mod (1+i) separable  (=> Z_(2)[i][u]/F_u etale; x0^2 = (1 - 4u)/D is a polynomial in u).
  U4   (p = 17 only, slow otherwise) F_u agrees with the E-route: (-D/4)^n F_t((1-4u)/D), F_t = psi_p(x)/p
       in t = x^2.

usage: python3 -I cons_b1.py 17 41 73
"""
import math
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cons_common as C  # noqa: E402
import pa2_etale as ET  # noqa: E402
import pa2_goodmodel as GM  # noqa: E402


def newton_slope_check(Fx, R):
    """Newton polygon of Fx(z + i) wrt v_{1+i}: returns (v(coef_0), N, all v(coef_k) >= 3(N-k)/2)."""
    S = R.shift(Fx, (0, 1))
    N = len(S) - 1
    vals = [C.vg(c) if c != (0, 0) else 10 ** 9 for c in S]
    ok = all(2 * vals[k] >= 3 * (N - k) for k in range(N + 1))
    return vals[0], N, ok, vals[N]


def ladder_vals(p):
    """2-adic valuation d of (N, D) along EllMulAlg.emMul at a p-torsion x0 (x0 a unit, v(x^2-1)=1,
    v(x^2+1)=3/2, v(x_P - x_Q) = v(x_P x_Q + 1) = 1 for P != +-Q): exact recursion, values in Fractions."""
    from fractions import Fraction as Fr
    dbl = lambda d: 4 * d + 3                       # noqa: E731  emDbl
    da = lambda dP, dQ, dM: 2 * (dP + dQ + 1) + dM  # noqa: E731  emDA
    one_i = lambda d: 2 * d + 1                     # noqa: E731  em1i
    dN = {0: None, 1: Fr(0), 2: dbl(Fr(0))}
    for n in range(3, p + 1):
        dN[n] = da(dN[n - 1], Fr(0), dN[n - 2])
    dH = {0: Fr(0), 1: one_i(Fr(0))}
    for k in range(2, p + 1):
        dH[k] = da(dH[k - 1], Fr(0), dH[k - 2])
    vals = []
    for b in range(0, p):
        for a in range(0, p):
            if a == 0 and b == 0:
                continue
            if b == 0:
                d = dN[a]
            else:
                col = {0: dN[b], 1: dH[b]}
                for aa in range(2, a + 1):
                    col[aa] = da(col[aa - 1], Fr(0), col[aa - 2])
                d = col[a]
            vals.append((d, a, b))
    return vals


def run(p, do_u4):
    t0 = time.time()
    N = (p * p - 1) // 2
    n = N // 2
    out = {}
    # ---------------- x0 side (route C's curve)
    Kx = 2 * N + 64
    R = C.Ring2K(Kx)
    psi = ET.divpoly_odd(p, Kx)
    pinv = pow(p, -1, R.M)
    Fx = [((c * pinv) % R.M, 0) for c in psi]
    fx2 = C.gp_to_f2(Fx)
    target = 1
    for _ in range(N):
        target = C.f2_mul_slow(target, 0b11)
    out['X0a'] = fx2 == target
    v0, NN, slope_ok, vlead = newton_slope_check(Fx, R)
    out['X0b'] = slope_ok and 2 * v0 == 3 * N and vlead == 0
    t1 = time.time()
    lv = ladder_vals(p)
    dmax = max(lv)
    dmean = float(sum(d for d, _, _ in lv)) / len(lv)
    nunit = sum(1 for d, _, _ in lv if d == 0)
    print('p=%d  X0a F_x == (x+1)^%d mod (1+i): %s | X0b Newton polygon of F_x(z+i): v(F(i)) = %d = 3N/2 (N=%d),'
          ' single slope 3/2: %s  [%.1fs]' % (p, N, out['X0a'], v0, N, out['X0b'], t1 - t0))
    print('      X0c route C ladder emMul at x0: v_2(Psi_beta(x0)) over a,b<p: max %s at (a,b)=(%d,%d) (~2^%.0f),'
          ' mean %.3g; units only for %d labels (beta in {1, i}); v_2(D_h) = 2d + 3/2 >= 3/2'
          % (dmax[0] if dmax[0] < 10 ** 6 else '%.3e' % float(dmax[0]), dmax[1], dmax[2],
             math.log2(float(dmax[0])), dmean, nunit))
    out['X0c'] = nunit == 2
    # ---------------- good model
    K = 64
    R = C.Ring2K(K)
    t2 = time.time()
    psiG = C.good_divpoly(p, R)
    out['U1lc'] = len(psiG) - 1 == N and psiG[-1] == (p % R.M, 0)
    pinv = pow(p, -1, R.M)
    FX = R.scal((pinv, 0), psiG)
    ebar = GM.ebar_divpolys(p)[p]
    out['U1red'] = C.gp_to_f2(FX) == ebar
    Fu = C.descend_u(FX, R)
    out['U2'] = len(Fu) - 1 == n and Fu[-1] == (1, 0)
    fu2 = C.gp_to_f2(Fu)
    out['U3'] = C.f2_gcd(fu2, C.f2_deriv(fu2)) == 1
    t3 = time.time()
    print('      U1 psi_p^good: deg %d, lc p: %s, F_X mod (1+i) == psibar_p(Ybar): %s | U2 F_X = F_u(X^2-iX), F_u monic'
          ' deg %d: %s | U3 F_u mod (1+i) separable: %s  [%.1fs]'
          % (N, out['U1lc'], out['U1red'], n, out['U2'], out['U3'], t3 - t2))
    if do_u4:
        # E-route: F_u = (-D/4)^n F_t((1-4u)/D), computed at high precision then compared mod 2^64
        Kb = 2 * N + 64
        Rb = C.Ring2K(Kb)
        psiE = ET.divpoly_odd(p, Kb)
        pinv = pow(p, -1, Rb.M)
        Ft = [((psiE[2 * k] * pinv) % Rb.M, 0) for k in range(n + 1)]
        Dinv = Rb.inv_unit(C.D)
        S = Rb.shift(Ft, Dinv)                                  # F_t(v + 1/D)
        # v = -(4/D) u :  coefficient k * (-4/D)^k, times (-D/4)^n  ->  coefficient k * (-D/4)^(n-k)
        mDq = Rb.norm([C.gm((-1, 0), C.D)])[0]                 # -D
        Fu2 = []
        okdiv = True
        for k in range(n + 1):
            c = S[k]
            e = 2 * (n - k)
            # c * (-D)^(n-k) / 4^(n-k)
            cc = c
            for _ in range(n - k):
                cc = ((cc[0] * mDq[0] - cc[1] * mDq[1]) % Rb.M, (cc[0] * mDq[1] + cc[1] * mDq[0]) % Rb.M)
            if cc[0] % (1 << e) or cc[1] % (1 << e):
                okdiv = False
            Fu2.append(((cc[0] >> e) % (1 << 64), (cc[1] >> e) % (1 << 64)))
        out['U4'] = okdiv and Fu2 == R.norm(Fu)
        print('      U4 E-route (-D/4)^n F_t((1-4u)/D) integral and == good-model F_u mod 2^64: %s  [%.1fs]'
              % (out['U4'], time.time() - t3))
    ok = all(out.values())
    print('      p=%d all: %s' % (p, ok), flush=True)
    return ok


def main():
    ps = [int(a) for a in sys.argv[1:]] or [17, 41]
    ok = True
    for p in ps:
        ok &= run(p, p <= 41)
    print('ALL OK' if ok else 'SOME CHECK FAILED')


if __name__ == '__main__':
    main()
