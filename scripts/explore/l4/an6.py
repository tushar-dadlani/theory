"""Two-prime step: Y1 = S_p + (p+1-a_p) st/p + lam (pib-1) t/pib + conj(lam) (pi-1) s/pi  (= 16 sqrt(p) Psi_{++}/W).
Check (i) against direct coset numerics for small p, (ii) exact min 2-adic valuation of all conjugates."""
import pickle, sys, cmath, math
from gq import *
from jalg import charpoly
sys.path.insert(0, '/shared/repos/theory/scripts/explore')
from arith import S
W = 2.6220575542921198
res = pickle.load(open(sys.argv[1], 'rb'))
direct = {}
if len(sys.argv) > 2:
    for p, ab, Ps in pickle.load(open(sys.argv[2], 'rb')):
        direct[p] = 16*math.sqrt(p)*Ps[(1, 1)]/W
tab = {}; cnt = 0
for p, a, b, l, Yp, Ym in res:
    lam = G(round(l.real), round(l.imag)); pi = G(a, b); pib = G(a, -b)
    Sp = S(p)[0]; ap = 2*a
    c = [G(Sp), mul(conj(lam), mul(add(pi, G(-1)), inv(pi))), mul(lam, mul(add(pib, G(-1)), inv(pib))), G(F(p + 1 - ap, p))]
    if p in direct:
        s = cmath.sqrt(complex(a, b)); t = math.sqrt(p)/s
        num = Sp + float(c[3][0])*s*t + complex(float(c[2][0]), float(c[2][1]))*t + complex(float(c[1][0]), float(c[1][1]))*s
        print('check p=%d: formula %.6f  direct %.6f' % (p, num.real, direct[p].real))
    cp = charpoly(c, pi, pib)
    mv = newton_min(cp)
    d = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
    vs = 99 if Sp == 0 else v2i(Sp)
    k = (d, vs, mv); tab[k] = tab.get(k, 0) + 1
print('(delta, v2(S_p), min v2 of conjugates of Y1): count')
for k in sorted(tab): print('  ', k, tab[k])
