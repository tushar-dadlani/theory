import sys; sys.path.insert(0,'.')
from dhcore import *
mp.mp.dps = 15
t1, t2 = float(sys.argv[1]), float(sys.argv[2])
found = []
import itertools
for t in [t1 + 0.25*i for i in range(int((t2-t1)/0.25)+1)]:
    for sg in [0.55, 0.7, 0.85, 1.0, 1.15, 1.3]:
        try:
            r = mp.findroot(f, mp.mpc(sg, t), tol=1e-18, maxsteps=30)
        except Exception: continue
        if abs(f(r)) < 1e-10 and float(mp.re(r)) > 0.5001 and t1 - 1 < float(mp.im(r)) < t2 + 1:
            k = (round(float(mp.re(r)), 6), round(float(mp.im(r)), 6))
            if k not in found: found.append(k); print('offline zero', k, flush=True)
print('done', found)
