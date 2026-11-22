import sys; sys.path.insert(0, '.')
import numpy as np, warnings
warnings.filterwarnings('ignore')
from arith import QA
qa = QA(int(2e4)); q0 = qa.q(0)
for L in [2.5, 3.0, 3.5, 4.0, 4.5, 5.0]:
    row = []
    for n in [21, 31, 41, 51, 61, 81, 101]:
        s = L/(n-1)
        qs = np.array([qa.q(k*s) for k in range(n)])
        M = qs[np.abs(np.subtract.outer(np.arange(n), np.arange(n)))]
        row.append('n=%d:%.2e' % (n, np.linalg.eigvalsh(M)[0]/q0))
    print('L=%g' % L, ' '.join(row), flush=True)
