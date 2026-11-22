# code control: same pipeline for zeta (a=1 all n, Q=1/pi, a=0 arch, plus pole); Gram min eigenvalues must be >= 0.
import sys; sys.path.insert(0, '.')
import numpy as np
from arith import *
from math import cosh, sinh
N = int(float(sys.argv[1])); umax = float(sys.argv[2]); h = 0.05
qa = QA(N, mod=(1, 1, 1, 1, 1), Q=1/pi, a=0)
print('c(2..10)', qa.c[2:11])
us = np.arange(0, umax+1e-9, h)
q = np.array([qa.q(u) + 2*cosh(u/2)*256*sinh(0.25)**4 for u in us])
print('q(0)', q[0], '(memo: 3.378887e-4)')
for s in [0.25, 0.1, 0.05]:
    k = int(round(s/h)); row = []
    for L in [4, 6, 8, 10, 12]:
        n = int(round(L/s))+1
        if (n-1)*k >= len(q): continue
        M = np.array([[q[abs(i-j)*k] for j in range(n)] for i in range(n)])
        row.append('L=%g:%.2e' % (L, np.linalg.eigvalsh(M)[0]/q[0]))
    print('s=%g' % s, ' '.join(row))
