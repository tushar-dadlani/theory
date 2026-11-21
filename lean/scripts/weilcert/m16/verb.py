# E5: Levinson-Durbin reflection (Verblunsky/Schur) coefficients of the mesh-d Weil Toeplitz sequence q(m),
# for the full form and for W_inf; rung m = support a_m = (m+1) d / 2.  PD of all sections <=> |alpha_j| < 1.
import sys, numpy as np, mpmath as mp; sys.path.insert(0, '/home/dev/pureport/port308/weil/m16')
import fcols
from math import log
mp.mp.dps = 40
d = float(sys.argv[1]); K = int(sys.argv[2])
o = fcols.cols(d, K)
def seq(S):
    c = o['inf'].copy()
    for n, v in o['pp'].items():
        p = min(q for q in range(2, n+1) if n % q == 0)
        if S == 'full' or p in S: c = c + v
    return c
def levinson(r):
    r = [mp.mpf(x) for x in r]
    a = [mp.mpf(1)]; E = r[0]; out = []
    for m in range(1, len(r)):
        acc = r[m] + sum(a[j]*r[m-j] for j in range(1, m))
        k = -acc/E; out.append((k, E))
        a = [mp.mpf(1)] + [a[j] + k*a[m-j] for j in range(1, m)] + [k]
        E = E*(1-k*k)
        if E <= 0: out.append(('stop', E)); break
    return out
for S in ['full', [], [2]]:
    r = seq(S); L = levinson(r)
    print('S =', S)
    for m, (k, E) in enumerate(L, 1):
        if k == 'stop': print('  positivity lost at m=%d (a=%.3f)' % (m, (m+1)*d/2)); break
        if m % 4 == 0 or abs(k) > 0.99:
            print('  m=%3d a=%.3f alpha=%+.6f 1-|a|=%.3e  E_m/r0=%.3e' % (m, (m+1)*d/2, float(k), float(1-abs(k)), float(E/r[0])))
