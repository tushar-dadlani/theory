import numpy as np, sys
d = np.load(sys.argv[1]); u = d['u']; q = d['q']; h = u[1]-u[0]
def ev(L, n):
    k = (L/(n-1))/h
    if abs(k-round(k)) > 1e-6: return None
    k = int(round(k))
    M = np.array([[q[abs(i-j)*k] for j in range(n)] for i in range(n)])
    w, V = np.linalg.eigh(M); return w[0]/q[0]
for L in [3, 3.5, 4, 4.5, 5, 5.5, 6, 7, 8]:
    out = []
    for n in [6, 8, 11, 16, 21, 26, 31, 41, 51, 61, 81, 101, 151, 201, 301]:
        e = ev(L, n)
        if e is not None: out.append('n=%d:%.2e' % (n, e))
    print('L=%g' % L, ' '.join(out))
