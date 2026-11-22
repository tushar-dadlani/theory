import sys; sys.path.insert(0,'.')
import numpy as np, warnings; warnings.filterwarnings('ignore')
from arith import QA
qa = QA(20000); q0 = qa.q(0)
print('c(80..95)/sqrt n:', [(m, round(qa.w[m], 4)) for m in range(80, 96)])
def lam(L, s=0.005, kill=()):
    w0 = qa.w.copy()
    for m in kill: qa.w[m] = 0.0
    n = int(round(L/s))+1
    qs = np.array([qa.q(k*s) for k in range(n)])
    qa.w[:] = w0
    M = qs[np.abs(np.subtract.outer(np.arange(n), np.arange(n)))]
    return np.linalg.eigvalsh(M)[0]/q0
for L in []:
    print(L, 'all: %.3e' % lam(L), ' without n=87: %.3e' % lam(L, kill=(87,)), ' without 87,88: %.3e' % lam(L, kill=(87, 88)))
print('---')
for L in [2.47, 2.48, 2.5, 2.6]:
    print(L, 'without 86: %.3e' % lam(L, kill=(86,)), ' without 84,86: %.3e' % lam(L, kill=(84, 86)), ' without 81..86: %.3e' % lam(L, kill=tuple(range(78, 87))))
