import numpy as np, sys
d = np.load(sys.argv[1]); q = d['q']; h = d['u'][1]-d['u'][0]
for L in [1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0]:
    out = []
    for s in [0.1, 0.05, 0.04, 0.025, 0.02, 0.0125, 0.01, 0.005, 0.0025]:
        k = int(round(s/h)); n = int(round(L/s))+1
        if (n-1)*k >= len(q) or n > 2001: continue
        M = q[np.abs(np.subtract.outer(np.arange(n), np.arange(n)))*k]
        out.append('s=%g:%.2e' % (s, np.linalg.eigvalsh(M)[0]/q[0]))
    print('L=%g' % L, ' '.join(out), flush=True)
