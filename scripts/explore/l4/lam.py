"""Gaussian twist values lambda_pi = 4 L(psibar chi_pi, 1) sqrt(pi) / W  (O(p) Eisenstein sum, g' = (2+2i) pi)
and single-prime coset sums."""
import sys, math, cmath, pickle
from multiprocessing import Pool
from zhao import primary, isprime, jacobi
from eis import E1
W = 2.6220575542921198
def lam(p):
    a, b = primary(p); binv = pow(b, -1, p); r1 = (-a*binv) % p
    pi = complex(a, b); g = complex(2, 2)*pi
    Lp = 0j; Pp = 0j; Pm = 0j
    for x in range(4*p):
        for y in (0, 1):
            u = x - 1
            if (2*u+2*y) % 8 or (2*y-2*u) % 8: continue
            c = jacobi((x + y*r1) % p, p)
            if c == 0: continue
            e = E1(complex(x, y)/g)
            if c == 1: Pp += e
            else: Pm += e
    Lpi = (Pp - Pm)/g; s = cmath.sqrt(pi)
    l = 4*Lpi*s/W
    Yp = 8*s*Pp/g/W          # = 4 sqrt(pi) (L_S'(1) + L_S'(pi)) / W ... (2 Psi'_+ normalised)
    Ym = -8*s*Pm/g/W         # its Galois conjugate (sqrt(pi) -> -sqrt(pi), coset swapped)
    return p, a, b, l, Yp, Ym
if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    ps = [p for p in range(lo, hi) if p % 8 == 1 and isprime(p)]
    with Pool(7) as pool: res = pool.map(lam, ps, chunksize=4)
    pickle.dump(res, open('lam_%d_%d.pkl' % (lo, hi), 'wb')); print(len(res))
