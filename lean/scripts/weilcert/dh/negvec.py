# the negative vector: lattice u_j = j/den, j=0..n-1; c = eigenvector of min eigenvalue, rounded to 1e-6;
# value <F,F> = sum_ij c_i c_j q(u_i-u_j) recomputed in mpmath (dps 30) from the arithmetic side.
import sys, json; sys.path.insert(0, '.')
import numpy as np, warnings; warnings.filterwarnings('ignore')
from arith import QA
import mpmath as mp
den = int(sys.argv[1]); L = float(sys.argv[2]); n = int(round(L*den))+1
qa = QA(int(2e4)); q0 = qa.q(0)
qs = np.array([qa.q(k/den) for k in range(n)])
M = qs[np.abs(np.subtract.outer(np.arange(n), np.arange(n)))]
w, V = np.linalg.eigh(M); c = V[:, 0]; c = c/np.max(np.abs(c))
cr = [int(round(x*1e6)) for x in c]   # c_j = cr_j / 10^6
mp.mp.dps = 30
K = (mp.sqrt(10-2*mp.sqrt(5))-2)/(mp.sqrt(5)-1)
A = [0, mp.mpf(1), K, -K, mp.mpf(-1)]
Nmax = int(mp.floor(mp.e**(mp.mpf(n-1)/den+2)))+1
cc = [mp.mpf(0)]*(Nmax+1)
for m in range(2, Nmax+1):
    v = A[m % 5]*mp.log(m)
    for d in range(2, m//2+1):
        if m % d == 0: v -= cc[d]*A[(m//d) % 5]
    cc[m] = v
def B(x):
    x = abs(x)
    if x <= 1: return mp.mpf(2)/3 - x*x + x**3/2
    if x <= 2: return (2-x)**3/6
    return mp.mpf(0)
def arch(u):
    G = lambda x: (B(x-u)+B(x+u))/2; G0 = G(0)
    def fn(x):
        with mp.workdps(mp.mp.dps + 80):
            x = mp.mpf(x); v = G0*mp.e**(-2*x)/x - 2*G(x)*mp.e**(-mp.mpf(3)/2*x)/(1-mp.e**(-2*x))
        return +v
    U = u+2
    pts = sorted(set([mp.mpf(0)] + [p for p in [u-2, u-1, 1-u, 2-u, u, u+1, mp.mpf(1), mp.mpf(2)] if 0 < p < U] + [U]))
    s = mp.quad(fn, pts)
    if G0: s += G0*mp.e1(2*U)
    return s
def qhp(u):
    s = B(u)*mp.log(5/mp.pi) + arch(u)
    for m in range(2, Nmax+1):
        lm = mp.log(m)
        s -= cc[m]/mp.sqrt(m)*(B(lm-u)+B(lm+u))
    return s
qh = [qhp(mp.mpf(k)/den) for k in range(n)]
r = [sum(cr[i]*cr[i+k] for i in range(n-k)) for k in range(n)]   # integer autocorrelation (times 10^12)
val = (r[0]*qh[0] + 2*sum(r[k]*qh[k] for k in range(1, n)))/mp.mpf(10)**12
nrm = sum(x*x for x in cr)/mp.mpf(10)**12
print('den', den, 'L', L, 'n', n, 'primes side n <=', Nmax)
print('float lam_min/q0 =', w[0]/q0, ' q0 float', q0, ' q0 mp', mp.nstr(qh[0], 20))
print('max |q_float - q_mp| =', max(abs(float(qh[k])-qs[k]) for k in range(n)))
print('<F,F> =', mp.nstr(val, 15), ' sum c^2 =', mp.nstr(nrm, 10), ' ratio/q0 =', mp.nstr(val/nrm/qh[0], 8))
json.dump({'den': den, 'n': n, 'c_times_1e6': cr, 'value': mp.nstr(val, 20), 'sumc2': mp.nstr(nrm, 20),
           'q': [mp.nstr(x, 25) for x in qh]}, open('negvec_%d_%g.json' % (den, L), 'w'))
