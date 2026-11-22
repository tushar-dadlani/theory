# Arithmetic side of q_DH(u) (Python units, W = sum_rho ghat(gamma)).
# q(u) = g(u) log(5/pi) + archDH(G_u) - sum_n c(n) n^{-1/2} [g(log n - u) + g(log n + u)],
# G_u = (g(.-u)+g(.+u))/2, g = cubic B-spline (hat*hat, hat on [-1,1]); c(n) = coefficients of -f'/f.
import numpy as np, sys
from math import log, pi, exp, sqrt
from scipy.integrate import quad
from scipy.special import exp1
KAP = (sqrt(10-2*sqrt(5))-2)/(sqrt(5)-1)
def Bspl(x):
    x = abs(x)
    if x <= 1: return 2/3 - x*x + x**3/2
    if x <= 2: return (2-x)**3/6
    return 0.0
def Bv(x):
    x = np.abs(x); r = np.zeros_like(x)
    m1 = x <= 1; m2 = (x > 1) & (x < 2)
    r[m1] = 2/3 - x[m1]**2 + x[m1]**3/2; r[m2] = (2-x[m2])**3/6
    return r
def coeffs(N, mod=(0, 1, KAP, -KAP, -1)):
    """c(n), 1<=n<=N, of -f'/f for f = sum a(n) n^-s, a periodic mod 5, a(1)=1: sum_{d|n} c(d) a(n/d) = a(n) log n."""
    n = np.arange(N+1, dtype=np.float64)
    a = np.array(mod)[np.arange(N+1) % 5].astype(np.float64)
    c = a*np.log(np.maximum(n, 1)); c[0] = 0.0; c[1] = 0.0
    for d in range(2, N//2+1):
        cd = c[d]
        if cd != 0.0:
            m = N//d
            c[2*d::d] -= cd*a[2:m+1]
    return c
def arch(u, a=1):
    """(1/2pi) int ghat_u(t) Re psi(1/4 + a/2 + it/2) dt, G_u even = (g(.-u)+g(.+u))/2. a=1: odd character (DH); a=0: zeta."""
    G = lambda x: 0.5*(Bspl(x-u)+Bspl(x+u))
    G0 = G(0.0); e = 0.5 + a
    fn = lambda x: (G0*exp(-2*x)/x if G0 else 0.0) - 2*G(x)*exp(-e*x)/(1-exp(-2*x))
    U = abs(u)+2
    bps = sorted(set([y for y in [abs(u)-2, abs(u)-1, abs(u), abs(u)+1, U, 1.0, 2.0] if 1e-6 < y <= U]))
    pts = [1e-300]+bps; s = 0.0
    for lo, hi in zip(pts[:-1], pts[1:]):
        s += quad(fn, lo, hi, limit=200, epsabs=1e-16, epsrel=1e-13)[0]
    if G0: s += G0*exp1(2*U)
    return s
class QA:
    def __init__(self, N, mod=(0, 1, KAP, -KAP, -1), Q=5/pi, a=1):
        self.N = N; self.c = coeffs(N, mod); self.Q = Q; self.a = a
        n = np.arange(N+1, dtype=np.float64); n[0] = 1
        self.L = np.log(n); self.w = self.c/np.sqrt(n)
    def parts(self, u):
        u = abs(u)
        hi = exp(u+2)
        if hi > self.N: raise ValueError('need N >= e^{u+2} = %g' % hi)
        lo = max(2, int(exp(u-2)))
        idx = slice(lo, int(hi)+1)
        pr = np.sum(self.w[idx]*Bv(self.L[idx]-u))
        if u < 2:
            j = slice(2, int(exp(2-u))+1)
            pr += np.sum(self.w[j]*Bv(self.L[j]+u))
        inf = Bspl(u)*log(self.Q) + arch(u, self.a)
        return inf, pr
    def q(self, u):
        inf, pr = self.parts(u); return inf - pr
if __name__ == '__main__':
    N = int(float(sys.argv[1]))
    qa = QA(N)
    print('c(1..40):', [round(x, 5) for x in qa.c[1:41]])
    for u in [0, 0.5, 1, 2, 4, 6, 8, 10]:
        if exp(u+2) <= N: print(u, qa.q(u))
