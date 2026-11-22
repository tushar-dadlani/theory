# check: arch_{3/4} via the W1011-type closed form (shift 3/4) against the x-space integral (arith.arch)
import sys, warnings; warnings.filterwarnings('ignore'); sys.path.insert(0, '.')
import mpmath as mp
from arith import arch
mp.mp.dps = 30
def specL(u):
    u = mp.mpf(u)
    return [(u, 3), (abs(u+1), -2), (abs(u-1), -2), (abs(u+2), mp.mpf(1)/2), (abs(u-2), mp.mpf(1)/2)]
def form(L, b0):
    g0 = sum(c*l**3 for l, c in L)/6; M0 = sum(c for l, c in L); M1 = sum(c*l for l, c in L); M2 = sum(c*l*l for l, c in L)
    G = mp.nsum(lambda k: (k+b0)**-4*sum(c*mp.e**(-l*(2*k+2*b0)) for l, c in L), [0, mp.inf])
    psi = mp.digamma(b0)
    return g0*psi - M1/4*mp.zeta(3, b0) + M0/8*mp.zeta(4, b0) - G/8, M2
for u in [0, 0.3, 1, 37/36., 2.5, 3]:
    v, M2 = form(specL(u), mp.mpf(3)/4)
    w, _ = form(specL(u), mp.mpf(1)/4)
    print(u, 'form3/4', mp.nstr(v, 15), 'x-int', arch(u, 1), '| form1/4', mp.nstr(w, 15), 'x-int', arch(u, 0), 'M2', M2)
