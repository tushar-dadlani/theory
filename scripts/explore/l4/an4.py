import pickle, sys, cmath
from gq import *
res = pickle.load(open(sys.argv[1], 'rb'))
bad = 0; tab = {}
for p, a, b, l, Yp, Ym in res:
    L = (round(l.real), round(l.imag)); err = abs(l - complex(*L))
    pi = G(a, b); s = cmath.sqrt(complex(a, b))
    chk = abs(Yp - ((complex(a, b) - 1)*s/complex(a, b) + l))   # Y' = (pi-1) sqrt(pi)/pi + lambda ?
    lam = G(*L)
    # char poly of Y': T^2 - 2 lam T + (lam^2 - (pi-1)^2/pi)
    pm1 = add(pi, G(-1))
    c0 = add(mul(lam, lam), neg(mul(mul(pm1, pm1), inv(pi)))); c1 = sc(-2, lam)
    mv = newton_min([c0, c1, G(1)])
    d = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
    vl = val(lam); vpi = val(pm1)
    key = (d, vl if vl < 9 else 'big', vpi, mv >= 3)
    tab[key] = tab.get(key, 0) + 1
    if err > 1e-6 or chk > 1e-6: bad += 1; print('numerics?', p, err, chk)
print('primes', len(res), 'numerical failures', bad)
print('(delta, v2(lambda), v2(pi-1), v2(Y\') >= 3): count')
for k in sorted(tab, key=str): print('  ', k, tab[k])
