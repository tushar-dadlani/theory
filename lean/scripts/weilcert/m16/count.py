# E1: number of negative eigenvalues of semi-local forms W_S on the hat span of PWL(a) (mesh d), even/odd,
# against the Kac-Murdock-Szego / Landau phase-space count (a/pi) * meas{t : Phi_S(t) < 0}.
import sys, numpy as np, json; sys.path.insert(0, '/home/dev/pureport/port308/weil/m16')
import fcols
from scipy.linalg import eigh, toeplitz
from scipy.special import digamma
from math import log, pi
def Phi(t, S, P=None):
    s = 0.5+1j*t
    v = np.real(digamma(0.25+0.5j*t)) - log(pi)
    for p in S:
        v = v - 2*np.real(log(p)*p**(-s)/(1-p**(-s)))
    return v
def meas_neg(S, T=4000, n=4000001):
    t = np.linspace(0, T, n); return 2*np.sum(Phi(t, S) < 0)*(t[1]-t[0])
def sectors(c, M, k, tol):
    Q = toeplitz(c); MM = toeplitz(M); h = k//2
    Be = np.zeros((k, h+1)); Bo = np.zeros((k, h))
    for j in range(h+1): Be[j, j] = 1; Be[k-1-j, j] = 1
    for j in range(h): Bo[j, j] = 1; Bo[k-1-j, j] = -1
    r = {}
    for nm, B in (('e', Be), ('o', Bo)):
        E = eigh(B.T@Q@B, B.T@MM@B, eigvals_only=True); r[nm] = (int(np.sum(E < -tol)), float(E[0]))
    return r
if __name__ == '__main__':
    d = float(sys.argv[1]); kmax = int(sys.argv[2])
    o = fcols.cols(d, kmax)
    primes = sorted(set(min(q for q in range(2, n+1) if n % q == 0) for n in o['pp']))
    Ss = [[], [2], [2, 3], [2, 3, 5], [2,3,5,7]]
    mn = {str(S): meas_neg(S) for S in Ss}
    print('meas{Phi_S<0}:', mn, flush=True)
    for k in range(9, kmax+1, 20):
        a = (k+1)*d/2; row = {'a': round(a, 4), 'k': k}
        for S in Ss + ['full']:
            c = o['inf'][:k].copy()
            for n, v in o['pp'].items():
                p = min(q for q in range(2, n+1) if n % q == 0)
                if S == 'full' or p in S: c = c + v[:k]
            r = sectors(c, o['M'][:k], k, 1e-9)
            pred = a/pi*mn[str(S)] if S != 'full' else 0
            row[str(S)] = (r['e'][0], r['o'][0], round(pred, 2), '%.2e' % min(r['e'][1], r['o'][1]))
        print(json.dumps(row), flush=True)
