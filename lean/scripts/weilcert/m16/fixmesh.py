# E8: fixed-mesh ladder. At fixed hat mesh d the Weil form on splines with knots in dZ is ONE Toeplitz sequence q_d(m);
# lambda_min of the k x k section (relative to the L2 Gram) as k grows: polynomial or superexponential decay?
import sys, mpmath as mp, numpy as np; sys.path.insert(0, '/home/dev/pureport/port308/weil'); import weil
sys.path.insert(0, '/home/dev/pureport/port308/weil/m16'); import fcols
from scipy.linalg import eigh, toeplitz
mp.mp.dps = int(sys.argv[3]) if len(sys.argv) > 3 else 30
d = mp.mpf(sys.argv[1]); K = int(sys.argv[2])
N = int(mp.exp((K+1)*d)) + 2; lam = weil.vonmangoldt(N)
q = []; Mc = []
for j in range(K):
    D = j*d
    Mc.append(weil.G(d, D, 0))
    q.append(weil.h_term(d, D) - weil.G(d, D, 0)*mp.log(mp.pi) + weil.arch_u(d, D) - weil.prime_term(d, D, lam))
def toe(c, k):
    Q = mp.matrix(k, k)
    for i in range(k):
        for j in range(k): Q[i, j] = c[abs(i-j)]
    return Q
of = fcols.cols(float(d), K); qf = of['inf'] + sum(of['pp'].values())
print('max |q_mp - q_float| =', max(abs(float(q[j]) - qf[j]) for j in range(K)))
for k in [int(x) for x in sys.argv[4].split(',')]:
    Li = mp.inverse(mp.cholesky(toe(Mc, k)))
    ev = sorted(mp.eigsy(Li*toe(q, k)*Li.T, eigvals_only=True))
    ef = eigh(toeplitz(qf[:k]), toeplitz(np.array([float(x) for x in Mc[:k]])), eigvals_only=True)
    print('d=%s k=%d a=%.3f lam_min mp=%.4e (float %.4e)  next %.3e %.3e' % (sys.argv[1], k, float((k+1)*d/2), float(ev[0]), ef[0], float(ev[1]), float(ev[2])), flush=True)
