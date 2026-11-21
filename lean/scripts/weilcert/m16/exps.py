import sys, numpy as np, json; sys.path.insert(0, '/home/dev/pureport/port308/weil/m16')
import fcols
from scipy.linalg import eigh, toeplitz, null_space
from math import log, pi, sqrt, exp
d = 0.02; KM = 200
o = fcols.cols(d, KM)
def basis(k, sec):
    h = k//2
    if sec == 'e':
        B = np.zeros((k, h+1))
        for j in range(h+1): B[j, j] = 1; B[k-1-j, j] = 1
    else:
        B = np.zeros((k, h))
        for j in range(h): B[j, j] = 1; B[k-1-j, j] = -1
    return B
def form(k, drop=(), S='full'):
    c = o['inf'][:k].copy()
    for n, v in o['pp'].items():
        p = min(q for q in range(2, n+1) if n % q == 0)
        if n in drop: continue
        if S == 'full' or p in S: c = c + v[:k]
    return toeplitz(c)
def lmin(Q, M, B):
    E, V = eigh(B.T@Q@B, B.T@M@B); return E[0], B@V[:, 0]
# ---- E2: edge-parity / Hellmann-Feynman for each prime power n as it enters
print('E2 first-order sign of W_n on ground states of the form without n (n = 2,3,4,5,7,8,9) just after entry')
for n in [2, 3, 4, 5, 7, 8, 9, 11, 13]:
    for eps in [0.005, 0.02, 0.05]:
        k = int(round((log(n)+2*eps)/d)) - 1; k += (k % 2 == 0); a = (k+1)*d/2
        if k > KM: continue
        M = toeplitz(o['M'][:k]); Wn = toeplitz(o['pp'][n][:k]) if n in o['pp'] else 0*M
        Q = form(k, drop=(n,), S='full')
        out = []
        for sec in 'eo':
            B = basis(k, sec); lam, v = lmin(Q, M, B)
            v = v/np.sqrt(v@M@v)
            out.append('%s: lam=%.2e  <v,W_n v>=%+.2e  edge s+s-=%+.2e' % (sec, lam, v@Wn@v, v[0]*v[-1]))
        print(' n=%d a=%.3f k=%d | ' % (n, a, k) + ' | '.join(out))
# ---- E3: Connes-Consani type constraints: W_inf on PWL(a) with f^(0)=0 and f^(+-i/2)=0
print('E3 W_inf with constraints int f = 0, int f e^{+-x/2} = 0 (and pole-only constraint variants)')
def moments(k, a):
    x = -a + d*(np.arange(k)+1)   # hat centres
    m0 = d*np.ones(k)
    # int hat_d(x-c) e^{x/2} = e^{c/2} * d * (sinh(d/4)/(d/4))^2
    fac = d*(np.sinh(d/4)/(d/4))**2
    return m0, fac*np.exp(x/2), fac*np.exp(-x/2)
for k in list(range(19, 200, 10)):
    a = (k+1)*d/2; M = toeplitz(o['M'][:k]); Q = toeplitz(o['inf'][:k])
    m0, mp_, mm = moments(k, a)
    res = []
    for name, C in (('none', None), ('pole', np.vstack([mp_, mm])), ('pole+0', np.vstack([m0, mp_, mm]))):
        B = np.eye(k) if C is None else null_space(C)
        E = eigh(B.T@Q@B, B.T@M@B, eigvals_only=True)
        res.append('%s: min %.3e  #neg %d' % (name, E[0], np.sum(E < -1e-9)))
    print(' a=%.2f  ' % a + ' | '.join(res))
# ---- E4: is every prime power necessary? drop one n from the full form
print('E4 drop a single prime power n from the full form: lambda_min (negative = n necessary)')
for k in [99, 149, 199]:
    a = (k+1)*d/2; M = toeplitz(o['M'][:k]); line = []
    for n in sorted(o['pp']):
        if log(n) >= 2*a: continue
        Q = form(k, drop=(n,)); E = eigh(Q, M, eigvals_only=True)
        line.append('%d:%.1e' % (n, E[0]))
    print(' a=%.2f ' % a + ' '.join(line))
