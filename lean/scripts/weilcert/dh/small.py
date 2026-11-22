import sys; sys.path.insert(0, '.')
import numpy as np, warnings
warnings.filterwarnings('ignore')
from arith import QA
qa = QA(int(2e4)); q0 = qa.q(0)
best = {}
for n in [8, 12, 16, 20, 25, 30, 40, 50, 60]:
    res = []
    for s in np.arange(0.02, min(0.6, 7.5/(n-1)), 0.005):
        qs = np.array([qa.q(k*s) for k in range(n)])
        M = qs[np.abs(np.subtract.outer(np.arange(n), np.arange(n)))]
        res.append((np.linalg.eigvalsh(M)[0]/q0, s))
    res.sort(); best[n] = res[0]
    print(n, 'best lam/q0 %.3e at s=%.3f (L=%.2f)' % (res[0][0], res[0][1], res[0][1]*(n-1)), flush=True)
