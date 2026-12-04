r"""C5 (docs/c5_scoping.md 3): the generator tower behind  p S_p = (1+i)^7 z,  checked mod split primes.

Tower (adjoined in this order; Z2 = Z_(2)[i]):
  g_0         = zeta  (zeta^p = 1)                       monic X^p - 1, coefficients in Z
  for each mu4-orbit O in  H u (E[pi]\0) u (E[pibar]\0), with a fixed representative v_O:
    xM_O      = x((1+i) W)                                monic Phi_k(X)/lc_k, deg 4^k, coefficients in Z2
    x2inv_O   = 1 / x(2 W)                                monic reversed Phi_k, deg 4^k, coefficients in Z
    w_O       = (1+i)(x_W^2-1)/(x_W^2+1)                  monic X^2 + xM_O * x2inv_O  (coefficients in B_prev)
  (W = [v_O] P0; k = least k >= 1 with 2^k = +-1 mod p, the doubling period of x on E[p]\0.)
  z = tau * ( W_H - N(pi-1)/16 (1+i) - ((pibar-1)/4) W_pi - ((pi-1)/4) W_pibar ),
  tau = sum_a leg(a) zeta^a,  W_H = sum_{O in H} w_O,  W_pi = sum_{O in E[pi]} leg(x) w_O, ...
  i.e. z is a Z2-linear combination of the monomials zeta^a * w_O.

Checks per orbit (mod l, both embeddings): zeta^p = 1; Phi_k(xM) = 0; Phi_k(x_2) = 0 (so the reversed
relation holds for 1/x_2); w^2 + xM * x2inv = 0; and p S_p = (1+i)^7 z with z rebuilt from generator values
only.  Phi_k is evaluated by the homogeneous doubling recursion (N, D) of docs/v_scoping.md 2.1, O(k).

usage: python3 c5_tower.py P1 [P2 ...]
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from c5_identity import C5Data, S_exact, leg
from probe_modl import split_primes, primary, ec_add, ec_i


def period(p):
    k = 1
    while pow(2, k, p) not in (1, p - 1): k += 1
    return k


def Phi(x, k, l):
    N, D = x % l, 1
    for _ in range(k):
        N2, D2 = N*N % l, D*D % l
        N, D = (N2 + D2)**2 % l, 4*N*D*(N2 - D2) % l
    return (N - x*D) % l


def orbit_reps(p, rp):
    """mu4-orbit representatives in H, E[pi]\\0 = {(x,0)}, E[pibar]\\0 = {(0,y)}."""
    seen = set(); H = []; Epi = []; Epb = []
    sig = lambda v: (rp*v[0] % p, (-rp*v[1]) % p)
    for x in range(p):
        for y in range(p):
            v = (x, y)
            if v == (0, 0) or v in seen: continue
            o = [v]
            for _ in range(3): o.append(sig(o[-1]))
            seen.update(o)
            if x and y and leg(x, p) == 1 and leg(y, p) == 1: H.append(v)
            elif y == 0: Epi.append(v)
            elif x == 0: Epb.append(v)
    return H, Epi, Epb


def run(p, nl=1):
    k = period(p); a0, b0 = primary(p); Sx, Sy = S_exact(p)
    ok = True; counts = None
    for lrec in split_primes(p, nl, seed=5):
        for sgn in (1, -1):
            D = C5Data(p, lrec, sgn); l, r = D.l, D.r; inv = lambda u: pow(u % l, -1, l)
            H, Epi, Epb = orbit_reps(p, D.lab.rp); counts = (len(H), len(Epi), len(Epb))
            ok &= pow(D.zeta, p, l) == 1
            gen = {}
            for v in H + Epi + Epb:
                a, b, W = D.pt[v]
                WM = ec_add(W, ec_i(W, r, l), l); W2 = ec_add(W, W, l)
                xM, x2 = WM[0], W2[0]; x2inv = inv(x2)
                ok &= Phi(xM, k, l) == 0 and Phi(x2, k, l) == 0
                w = D.w[v]
                ok &= (w*w + xM*x2inv) % l == 0
                gen[v] = w
            tau = sum(leg(a, p) * pow(D.zeta, a, l) for a in range(1, p)) % l
            WH = sum(gen[v] for v in H) % l
            Wpi = sum(leg(v[0], p) * gen[v] for v in Epi) % l
            Wpb = sum(leg(v[1], p) * gen[v] for v in Epb) % l
            A1, B1 = a0 - 1, b0; nrm = (A1*A1 + B1*B1)//16
            G = lambda u, v: (u + v*r) % l
            z = tau * (WH - nrm*(1 + r) - G(A1//4, -B1//4)*Wpi - G(A1//4, B1//4)*Wpb) % l
            ok &= p * G(Sx, Sy) % l == pow(1 + r, 7, l) * z % l
    m = 1 + 3*sum(counts)
    print('p=%d k=%d (relation degree 4^k = %d) orbits H/Epi/Epibar = %s, generators m = %d : %s'
          % (p, k, 4**k, counts, m, 'all relations OK' if ok else 'FAIL'), flush=True)
    return ok


if __name__ == '__main__':
    ps = [int(a) for a in sys.argv[1:]]
    if not ps: print(__doc__.split('usage:')[1].strip()); sys.exit(1)
    bad = sum(not run(p) for p in ps)
    print('failures', bad)
