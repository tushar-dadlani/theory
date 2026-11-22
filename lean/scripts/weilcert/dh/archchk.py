import sys; sys.path.insert(0, '.')
from arith import arch
import mpmath as mp
mp.mp.dps = 20
def ghat(t): return 16*mp.sin(t/2)**4/t**4 if t != 0 else mp.mpf(1)
for u in [0.5, 37/36]:
    for a in [1]:
        F = lambda t: ghat(t)*mp.cos(t*u)*mp.re(mp.digamma(mp.mpf(1)/4 + mp.mpf(a)/2 + 1j*t/2))
        I = 2*mp.quad(F, mp.linspace(0, 400, 801))/(2*mp.pi)
        # tail beyond 400 approx: ghat avg 6/t^4 * log(t/2)
        print(u, a, float(I), arch(u, a))
