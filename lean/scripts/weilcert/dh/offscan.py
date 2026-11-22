# locate off-line zeros (sigma > 1/2) of f in given t-segments by Newton from a grid of starts.
import sys, json; sys.path.insert(0,'.')
from dhcore import *
mp.mp.dps = 25
segs = json.loads(sys.argv[1]); out = []
for a, b in segs:
    found = []
    t = a
    while t <= b:
        for sg in [0.55, 0.65, 0.75, 0.85, 1.0, 1.15, 1.3]:
            try: r = mp.findroot(f, mp.mpc(sg, t), tol=1e-18, maxsteps=50)
            except Exception: continue
            if abs(f(r)) < 1e-12 and mp.re(r) > 0.5000001 and a <= mp.im(r) <= b:
                if all(abs(r - x) > 1e-8 for x in found):
                    found.append(r); print('seg', a, b, 'zero', mp.nstr(r, 15), flush=True)
        t += 0.5
    out += [[float(mp.re(r)), float(mp.im(r)), mp.nstr(r, 20)] for r in found]
json.dump(out, open(sys.argv[2], 'w'))
