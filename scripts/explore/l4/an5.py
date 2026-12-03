import pickle, sys, cmath
from gq import *
res = pickle.load(open(sys.argv[1], 'rb'))
tab = {}
for p, a, b, l, Yp, Ym in res:
    lam = G(round(l.real), round(l.imag)); pi = G(a, b); pm1 = add(pi, G(-1))
    c0 = add(mul(lam, lam), neg(mul(mul(pm1, pm1), inv(pi)))); c1 = sc(-2, lam)
    # both root valuations from Newton polygon of T^2 + c1 T + c0
    v0, v1 = val(c0), val(c1)
    if v1 < v0/2: rv = (v1, v0 - v1)
    else: rv = (v0/2, v0/2)
    d = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
    k = (d, rv); tab[k] = tab.get(k, 0) + 1
for k in sorted(tab, key=str): print(k, tab[k])
