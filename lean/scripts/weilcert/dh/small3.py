import sys; sys.path.insert(0, '.')
import numpy as np, warnings
warnings.filterwarnings('ignore')
from arith import QA
qa = QA(int(2e4)); q0 = qa.q(0)
for den in [24, 28, 32, 36, 40]:
    s = 1/den; row = []
    for L in [2.5, 3.0, 3.5, 4.0]:
        n = int(round(L*den))+1
        qs = np.array([qa.q(k*s) for k in range(n)])
        M = qs[np.abs(np.subtract.outer(np.arange(n), np.arange(n)))]
        row.append('L=%g(n=%d):%.2e' % (L, n, np.linalg.eigvalsh(M)[0]/q0))
    print('s=1/%d' % den, ' '.join(row), flush=True)
