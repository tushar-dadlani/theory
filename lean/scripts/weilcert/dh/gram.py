import numpy as np, sys
d = np.load(sys.argv[1]); u = d['u']; q = d['q']; h = u[1]-u[0]
for s in [1.0, 0.5, 0.25, 0.1, 0.05]:
    k = int(round(s/h))
    row = []
    for L in [2, 4, 6, 8, 10, 12, 13, 14, 15]:
        n = int(round(L/s))+1
        if (n-1)*k >= len(q): continue
        M = np.array([[q[abs(i-j)*k] for j in range(n)] for i in range(n)])
        ev = np.linalg.eigvalsh(M)
        row.append('L=%g:%.2e' % (L, ev[0]/q[0]))
    print('s=%g' % s, ' '.join(row))
