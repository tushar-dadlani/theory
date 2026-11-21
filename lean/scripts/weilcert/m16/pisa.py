# E6: Pisarenko / Caratheodory-Fejer test. Q - lam_min M is a singular PSD Toeplitz matrix; if lam_min is simple,
# the kernel vector's polynomial has all roots on |z|=1 (classical). Angles theta_j / d vs zeta zeros.
import sys, json, numpy as np, mpmath as mp
sys.path.insert(0, '/home/dev/pureport/port308/weil/m13'); import eig as E
mp.mp.dps = 30
Z = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062, 37.586178, 40.918719, 43.327073, 48.005151, 49.773832,
     52.970321, 56.446248, 59.347044, 60.831779, 65.112544, 67.079811, 69.546402, 72.067158, 75.704691, 77.144840]
for A in sys.argv[1:]:
    o = E.load(A, 79); k = 79; d = 2*float(A)/(k+1)
    c = E.col(o, {2,3,5,7,11,13})
    Q = E.toe(c); M = E.toe([mp.mpf(x) for x in o['M']])
    Lc = mp.cholesky(M); Li = mp.inverse(Lc)
    ev, V = mp.eigsy(Li*Q*Li.T)
    idx = sorted(range(k), key=lambda i: ev[i])
    v = Li.T*V[:, idx[0]]
    lam = [float(ev[i]) for i in idx[:3]]
    par = float(sum(v[j]*v[k-1-j] for j in range(k))/sum(v[j]**2 for j in range(k)))
    r = mp.polyroots([v[j] for j in range(k)][::-1], maxsteps=400, extraprec=200)
    mods = [float(abs(x)) for x in r]; ang = sorted(float(mp.arg(x))/d for x in r if mp.arg(x) > 0)
    print('A=%s d=%.4f lam0..2=%s parity=%+.3f  max||z|-1|=%.2e' % (A, d, ['%.3e' % x for x in lam], par, max(abs(m-1) for m in mods)))
    print('  angles/d:', ' '.join('%.4f' % x for x in ang[:14]))
    print('  nearest zero err:', ' '.join('%.1e' % min(abs(x-z) for z in Z) for x in ang[:12]))
