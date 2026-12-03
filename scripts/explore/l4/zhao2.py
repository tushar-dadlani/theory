"""Coset sums Psi_{e1 e2} = (1/g) sum_{beta: chi_pi = e1, chi_pibar = e2} E1(beta/g), g = (2+2i)p."""
import sys, math, cmath
from multiprocessing import Pool
from fractions import Fraction
from zhao import primary, S, isprime, jacobi
from eis import E1
W = 2.6220575542921198

def cosets(p):
    a, b = primary(p); binv = pow(b, -1, p)
    r1 = (-a*binv) % p; r2 = (a*binv) % p
    g = complex(2, 2)*p; M = 4*p
    Ps = {(e1, e2): 0j for e1 in (1, -1) for e2 in (1, -1)}
    for x in range(M):
        for y in range(M):
            u = x - 1
            if (2*u+2*y) % 8 or (2*y-2*u) % 8: continue
            c1 = jacobi((x + y*r1) % p, p); c2 = jacobi((x + y*r2) % p, p)
            if c1 == 0 or c2 == 0: continue
            Ps[(c1, c2)] += E1(complex(x, y)/g)
    return p, (a, b), {k: v/(2*g) for k, v in Ps.items()}

def gauss_round(z, den, tol=1e-6):
    re = round(z.real*den); im = round(z.imag*den)
    if abs(z.real*den - re) < tol*max(1, abs(re)) and abs(z.imag*den - im) < tol*max(1, abs(im)):
        return (Fraction(re, den), Fraction(im, den))
    return None

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    ps = [p for p in range(lo, hi) if isprime(p) and p % 8 == 1]
    import pickle
    with Pool(7) as pool:
        res = pool.map(cosets, ps)
    pickle.dump(res, open('cosets_%d_%d.pkl' % (lo, hi), 'wb'))
    print('done', len(res))
