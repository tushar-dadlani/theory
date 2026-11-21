# Move 16: fast float64 per-place Toeplitz columns of the Weil form on the hat basis with mesh (half-width) d.
# q_X(j) = X-part of W(hat_d * hat_d(. - j d)); same conventions as weil.py / m13/cols.py (Python units, W = sum_rho h(gamma)).
import numpy as np
from scipy.integrate import quad
from math import log, sqrt, pi, cosh, sinh, exp
def Bspl(x):
    x = abs(x)
    if x <= 1: return 2/3 - x*x + x**3/2
    if x <= 2: return (2-x)**3/6
    return 0.0
def G(d, D, u): return d*Bspl((u-D)/d)
def vm(N):
    lam = np.zeros(N+1); s = np.ones(N+1, bool); s[:2] = False
    for p in range(2, N+1):
        if s[p]:
            s[2*p::p] = False; q = p
            while q <= N: lam[q] = log(p); q *= p
    return lam
def arch(d, D):
    G0 = G(d, D, 0.0)
    f = lambda u: (G0*exp(-2*u)/u if G0 else 0.0) - 2*0.5*(G(d, D, u)+G(d, D, -u))*exp(-u/2)/(1-exp(-2*u))
    U = abs(D)+2*d
    bps = sorted(set([x for x in [abs(D)-2*d, abs(D)-d, abs(D), abs(D)+d, U, 2*d, d] if 0 < x <= U]))
    pts = [1e-300] + bps
    s = 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        s += quad(f, a, b, limit=200, epsabs=1e-15, epsrel=1e-13)[0]
    if G0:  # tail beyond U: G0 * E1(2U)
        from scipy.special import exp1
        s += G0*exp1(2*U)
    return s
def cols(d, k, nmax=None):
    Amax = (k+1)*d/2  # support half-width of the full k-hat span
    N = int(exp((k+1)*d))+2
    lam = vm(N)
    pps = [n for n in range(2, N+1) if lam[n] and log(n) < (k+1)*d]
    o = {'d': d, 'k': k, 'M': np.zeros(k), 'inf': np.zeros(k), 'pole': np.zeros(k), 'pp': {}}
    for n in pps: o['pp'][n] = np.zeros(k)
    for j in range(k):
        D = j*d
        o['M'][j] = G(d, D, 0.0)
        o['pole'][j] = d*d*2*cosh(D/2)*(sinh(d/4)/(d/4))**4
        o['inf'][j] = o['pole'][j] - G(d, D, 0.0)*log(pi) + arch(d, D)
        for n in pps:
            L = log(n)
            if abs(L-D) < 2*d or abs(L+D) < 2*d:
                o['pp'][n][j] = -lam[n]/sqrt(n)*(G(d, D, L)+G(d, D, -L))
    return o
