"""Floating-point check of the cusp formula for EVERY rational x = P/Q (any Q >= 1, even Q included):

    kappa(P/Q) = (1/(Q*varpi)) * sum_{beta in Z[i]/4Q, beta = 1 mod (2+2i)} e(P*N(beta)/(4Q)) * E1*(beta/(4Q); Z[i])

with E1*(z) = zeta(z) - pi*conj(z) for the lattice Z[i] (theta_1 formula, scripts/explore/l4/eis.py),
varpi = 4*E1*(1/(2+2i))/(2+2i) = 2.62205755... (so the right side is a ratio of E1* values), kappa the
32a2 cusp recursion of BSD41Kappa.kapO.  Equivalently F(P/(4Q)) = kappa(P/Q) F(0) for the Eichler integral
F(tau) = (1/2 pi i) sum_{alpha = 1 (2+2i)} e(N(alpha) tau)/conj(alpha): the cusp value of the Eichler
integral is the e(N beta tau)-weighted sum of Kronecker-Eisenstein values (Hecke's computation, termwise).

usage: python3 cusp_float.py QMAX        (all P/Q with 1 <= Q <= QMAX, 0 <= P < 4Q, gcd(P,Q)=1)
"""
import sys, os, cmath, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'l4'))
from eis import E1
from cusp_modl import kap

g0 = complex(2, 2); W = (4*E1(1/g0)/g0).real

def K(P, Q):
    M = 4*Q; s = 0j
    for x in range(M):
        for y in range(M):
            if (2*(x - 1) + 2*y) % 8 or (2*y - 2*(x - 1)) % 8: continue
            s += cmath.exp(2j*math.pi*P*(x*x + y*y)/M)*E1(complex(x, y)/M)
    return s/(Q*W)

if __name__ == '__main__':
    if len(sys.argv) != 2: print(__doc__.split('usage:')[1].strip()); sys.exit(1)
    qmax = int(sys.argv[1]); worst = 0; cnt = 0
    for Q in range(1, qmax + 1):
        for P in range(0, 4*Q):
            if math.gcd(P, Q) != 1: continue
            k = kap(P, Q); err = abs(K(P, Q) - complex(*k)); worst = max(worst, err); cnt += 1
    print('varpi = %.12f; checked %d fractions, max |K - kappa| = %.2e' % (W, cnt, worst))
