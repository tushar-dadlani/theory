import sys, numpy as np; sys.path.insert(0, '/home/dev/pureport/port308/weil/m16'); import fcols
from scipy.linalg import eigh, toeplitz, null_space
for d in [0.02, 0.01, 0.005]:
    K = int(round(2*0.95/d)); o = fcols.cols(d, K)
    def thr(name):
        prev = None
        for k in range(int(0.5*2/d), K, 1):
            a = (k+1)*d/2; M = toeplitz(o['M'][:k]); Q = toeplitz(o['inf'][:k])
            x = -a + d*(np.arange(k)+1); fac = d*(np.sinh(d/4)/(d/4))**2
            C = [fac*np.exp(x/2), fac*np.exp(-x/2)] + ([d*np.ones(k)] if name == 'pole+0' else [])
            B = null_space(np.vstack(C)); e = eigh(B.T@Q@B, B.T@M@B, eigvals_only=True)[0]
            if e < 0: return prev, a, e
            prev = (a, e)
    print('d=%.3f' % d, 'pole:', thr('pole'), ' pole+0:', thr('pole+0'), flush=True)
