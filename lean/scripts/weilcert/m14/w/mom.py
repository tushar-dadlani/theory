# moments m_k^a, m_k^b (k<=N) at dps, Gauss-Legendre; dump json
import sys, json, mpmath
from mpmath import mp, mpf
N, dps, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
mp.dps = dps
X, hw, deg = mpf(7), mpf(1)/16, 12
GL = mpmath.calculus.quadrature.GaussLegendre(mp)
nodes = GL.calc_nodes(4, mp.prec)
ma = [mpf(0)]*(N+1); mb = [mpf(0)]*(N+1)
for p in range(int(X/hw)):
    lo = p*hw
    for (x0, w0) in nodes:
        x = lo + hw*(x0+1)/2; w = w0*hw/2
        ex = mp.exp(x); ps = mpf(0); m = 1
        while True:
            t = mp.exp(-mp.pi*m*m*ex); ps += t; m += 1
            if t < mpf(10)**(-dps-20): break
        fb = w*ps; fa = fb*mp.exp(x/2); xp = mpf(1)
        for k in range(N+1):
            ma[k] += fa*xp; mb[k] += fb*xp; xp *= x
json.dump({"ma":[str(x) for x in ma],"mb":[str(x) for x in mb]}, open(out,"w"))
