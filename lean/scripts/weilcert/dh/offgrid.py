# locate off-line zeros (sigma > 1/2) of the DH function in a t-segment: |f| grid minima, then Newton.
import sys, json; sys.path.insert(0,'.')
from dhcore import *
import numpy as np
mp.mp.dps = 15
a, b = float(sys.argv[1]), float(sys.argv[2])
sg = np.arange(0.52, 1.45, 0.03); ts = np.arange(a, b, 0.06)
V = np.array([[abs(f(mp.mpc(x, t))) for x in sg] for t in ts])
cands = []
for i in range(1, len(ts)-1):
    for j in range(1, len(sg)):
        v = V[i, j]; nb = V[max(i-1,0):i+2, max(j-1,0):j+2]
        if v <= nb.min(): cands.append((v, sg[j], ts[i]))
cands.sort()
mp.mp.dps = 25
res = []
for v, x, t in cands[:12]:
    try: r = mp.findroot(f, mp.mpc(x, t), tol=1e-18, maxsteps=50)
    except Exception: continue
    if abs(f(r)) < 1e-15 and mp.re(r) > 0.5000001 and all(abs(r-y) > 1e-8 for y in res): res.append(r)
for r in res: print('zero', mp.nstr(r, 18), flush=True)
json.dump([[mp.nstr(mp.re(r), 20), mp.nstr(mp.im(r), 20)] for r in res], open('off_%d_%d.json' % (a, b), 'w'))
