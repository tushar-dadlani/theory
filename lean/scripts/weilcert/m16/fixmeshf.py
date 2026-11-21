import sys, numpy as np; sys.path.insert(0, '/home/dev/pureport/port308/weil/m16'); import fcols
from scipy.linalg import eigh, toeplitz
for d, K in [(0.04, 400), (0.1, 200), (0.2, 100)]:
    o = fcols.cols(d, K); q = o['inf'] + sum(o['pp'].values()); qi = o['inf']
    out = []
    for k in [25, 50, 100, 200, 300, 400]:
        if k > K: continue
        M = toeplitz(o['M'][:k]); e = eigh(toeplitz(q[:k]), M, eigvals_only=True); ei = eigh(toeplitz(qi[:k]), M, eigvals_only=True)
        out.append('k=%d a=%.1f lmin=%.2e #neg_inf=%d' % (k, (k+1)*d/2, e[0], np.sum(ei < 0)))
    print('d=%.2f: ' % d + ' | '.join(out), flush=True)
