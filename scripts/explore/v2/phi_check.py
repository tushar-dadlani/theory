"""Gap V (docs/v_scoping.md): exact checks for the valuation-free ("integrality") form of Lemma A.

1. The doubling-period polynomial.  With the homogeneous doubling map on y^2 = x^3 - x,
       N_{j+1} = (N_j^2 + D_j^2)^2,   D_{j+1} = 4 N_j D_j (N_j^2 - D_j^2),   (N_0, D_0) = (X, 1),
   Phi_k(X) = N_k(X) - X*D_k(X) in Z[X].  Claims (proved on paper by induction, checked here for k <= KMAX):
       deg N_k = 4^k, lc N_k = 1, N_k(0) = 1 (k >= 1);  deg D_k = 4^k - 1, lc D_k = 4^k, D_k(0) = 0;
       so  deg Phi_k = 4^k,  lc Phi_k = 1 - 4^k (odd),  Phi_k(0) = 1.
   Hence for every x with a doubling orbit of period k (x_k = x_0):  1/x is a root of the MONIC reversed
   polynomial (an algebraic integer) and x is integral over Z[1/(4^k - 1)].
2. Division-free orbit identity N_j(x_0) = x_j * D_j(x_0)  (checked mod split primes l on real torsion).
3. For every point W of exact order p (p | 2^k -+ 1): Phi_k(x_W) = 0 mod l, and the mu4-orbit unit
       w = (1+i)(x^2-1)/(x^2+1)  satisfies  w^2 = - x((1+i)W) / x(2W)
   (with x((1+i)w) computed by the group law, not by the formula).

usage: python3 phi_check.py [KMAX] [P ...]      (default KMAX=4, P = 3 5 17 13 41)
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'l4'))
from probe_modl import ec_add, ec_mul, ec_i, split_primes, random_point, isprime
import random

def padd(f, g):
    n = max(len(f), len(g)); return [(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)]
def pneg(f): return [-c for c in f]
def pmul(f, g):
    r = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g): r[i + j] += a * b
    return r
def trim(f):
    while len(f) > 1 and f[-1] == 0: f = f[:-1]
    return f

def iterates(k):
    N, D = [0, 1], [1]
    out = []
    for _ in range(k):
        N2, D2 = pmul(N, N), pmul(D, D)
        N, D = trim(pmul(padd(N2, D2), padd(N2, D2))), trim(pmul([4], pmul(pmul(N, D), padd(N2, pneg(D2)))))
        out.append((N, D))
    return out

def check_poly(KMAX):
    for k, (N, D) in enumerate(iterates(KMAX), 1):
        Phi = trim(padd(N, pneg(pmul([0, 1], D))))
        ok = (len(N) - 1 == 4**k and N[-1] == 1 and N[0] == 1 and len(D) - 1 == 4**k - 1 and D[-1] == 4**k
              and D[0] == 0 and len(Phi) - 1 == 4**k and Phi[-1] == 1 - 4**k and Phi[0] == 1)
        print(f"k={k}: deg Phi={len(Phi)-1}, lc Phi={Phi[-1]}, Phi(0)={Phi[0]}, claims {'OK' if ok else 'FAIL'}")
        assert ok
    return iterates(KMAX)

def peval(f, x, l):
    r = 0
    for c in reversed(f): r = (r * x + c) % l
    return r

def check_torsion(p, its):
    k = next(k for k in range(1, p) if pow(2, k, p) in (1, p - 1))
    l, A, B, s, t = split_primes(p, 1)[0]
    r = (-A * pow(B, -1, l)) % l; assert r * r % l == l - 1
    Ncnt = (A - 1)**2 + B * B; rnd = random.Random(l)
    # all points of order p: E[p] = (Z/p)^2 inside E(F_l); get two generators P0, [i]P0
    while True:
        R = random_point(l, rnd); P0 = ec_mul(Ncnt // (p * p) if (Ncnt // p) % p == 0 else Ncnt // p, R, l)
        if P0 is not None and ec_mul(p, P0, l) is None: break
    iP0 = ec_i(P0, r, l)
    nchk = 0
    for a in range(p):
        for b in range(p):
            if a == 0 and b == 0: continue
            W = ec_add(ec_mul(a, P0, l), ec_mul(b, iP0, l), l)
            if W is None: continue
            x = W[0]
            # division-free orbit identity, homogeneous iterates evaluated directly
            Nj, Dj, xj = x, 1, x
            for j in range(k):
                Nj, Dj = (Nj * Nj + Dj * Dj)**2 % l, 4 * Nj * Dj * (Nj * Nj - Dj * Dj) % l
                xj = ec_mul(2**(j + 1), W, l)[0]
                assert (Nj - xj * Dj) % l == 0
            assert (Nj - x * Dj) % l == 0           # period k:  Phi_k(x) = 0
            if k <= len(its):
                N, D = its[k - 1]; assert (peval(N, x, l) - x * peval(D, x, l)) % l == 0
            xM = ec_add(W, ec_i(W, r, l), l)[0]     # x((1+i)W) by the group law
            assert (xM * 2 * r * x - (x * x - 1)) % l == 0
            x2 = ec_mul(2, W, l)[0]
            w = (1 + r) * (x * x - 1) * pow(x * x + 1, -1, l) % l
            assert (w * w * x2 + xM) % l == 0
            nchk += 1
    print(f"p={p}: period k={k} (2^k = +-1 mod p), l={l}: {nchk} points of order p: orbit identity, "
          f"Phi_k(x)=0{' (explicit poly)' if k <= len(its) else ' (homogeneous eval)'}, x_M formula, w^2=-x_M/x_2P  OK")

if __name__ == '__main__':
    KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    Ps = [int(a) for a in sys.argv[2:]] or [3, 5, 17, 13, 41]
    its = check_poly(KMAX)
    for p in Ps: check_torsion(p, its)
