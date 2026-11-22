# on-line zeros (sign changes of Z) and argument-principle counts N(T); prints segment deficits.
import sys, json; sys.path.insert(0,'.')
from dhcore import *
mp.mp.dps = 18
T = float(sys.argv[1]); step = float(sys.argv[2])
def theta(t):  # continuous arg of (5/pi)^{(s+1)/2} Gamma((s+1)/2) at s=1/2+it
    s = mp.mpc(0.5, t)
    return mp.im(((s+1)/2)*mp.log(5/mp.pi) + mp.loggamma((s+1)/2))
def Zr(t):
    s = mp.mpc(0.5, t)
    return mp.re(mp.exp(1j*theta(t))*f(s))
# sign changes
ts = [0.05+step*i for i in range(int((T-0.05)/step)+1)]
vals = [Zr(t) for t in ts]
zs = []
for i in range(len(ts)-1):
    if vals[i]*vals[i+1] < 0:
        zs.append(float(mp.findroot(Zr, (ts[i], ts[i+1]), solver='anderson')))
# N(T) via arg along 3 -> 3+iT -> 1/2+iT
def argpath(T):
    pts = [mp.mpc(3, y) for y in mp.linspace(0, T, int(T*2)+2)] + [mp.mpc(x, T) for x in mp.linspace(3, 0.5, 400)]
    a = 0.0; prev = f(pts[0])
    for p in pts[1:]:
        v = f(p); d = float(mp.im(mp.log(v/prev)))
        a += d; prev = v
    return a
def N(T): return (theta(T) + argpath(T))/mp.pi
json.dump(zs, open('online_%d.json' % int(T), 'w'))
segs = list(range(0, int(T)+1, 10))
for a, b in zip(segs[:-1], segs[1:]):
    if b == 0: continue
    na = float(N(a)) if a > 0 else 0.0
    nb = float(N(b))
    sc = sum(1 for z in zs if a < z <= b)
    print(a, b, 'N', round(nb-na, 3), 'online', sc, 'deficit', round(nb-na-sc, 3), flush=True)
print('total online', len(zs))
