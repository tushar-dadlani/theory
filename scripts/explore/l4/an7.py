"""Locality of the bookkeeping: for delta(p) = 1, replace S_p by 16 and lambda by 4i*u (u = +-1) and test
v2(conjugates of 16 + A st + B t + B' s) >= 5.  Also record lambda mod 8."""
import pickle, sys
from gq import *
from jalg import charpoly
res = pickle.load(open(sys.argv[1], 'rb'))
tab = {}
for p, a, b, l, Yp, Ym in res:
    d = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
    if not d: continue
    L = (round(l.real), round(l.imag))
    pi = G(a, b); pib = G(a, -b)
    out = []
    for lam in (G(0, 4), G(4, 0), G(*L)):
        c = [G(16), mul(conj(lam), mul(add(pi, G(-1)), inv(pi))), mul(lam, mul(add(pib, G(-1)), inv(pib))), G(F(p + 1 - 2*a, p))]
        out.append(newton_min(charpoly(c, pi, pib)) >= 5)
    k = ((L[0] % 8, L[1] % 8), tuple(out)); tab[k] = tab.get(k, 0) + 1
print('(lambda mod 8, [ok with 4i, ok with 4, ok with true lambda]) : count')
for k in sorted(tab): print('  ', k, tab[k])
