"""Held-out range: lambda_pi via O(p) Eisenstein sum, S_p via Birch sum, then exact checks:
 (G1) v2(lambda)=2 <=> delta(p)=1 ;  (I2) v2(Y') >= 5/2 ;  (I1) v2(Y1) >= 5 ;  v2(S_p)=4 <=> delta=1."""
import sys, pickle
from multiprocessing import Pool
from lam import lam
from gq import *
from jalg import charpoly
sys.path.insert(0, '/shared/repos/theory/scripts/explore')
from arith import S, isprime
def job(p):
    p, a, b, l, Yp, Ym = lam(p)
    L = (round(l.real), round(l.imag)); err = abs(l - complex(*L))
    Sp = S(p)[0]
    lamq = G(*L); pi = G(a, b); pib = G(a, -b); pm1 = add(pi, G(-1))
    c0 = add(mul(lamq, lamq), neg(mul(mul(pm1, pm1), inv(pi)))); c1 = sc(-2, lamq)
    i2 = newton_min([c0, c1, G(1)])
    c = [G(Sp), mul(conj(lamq), mul(pm1, inv(pi))), mul(lamq, mul(add(pib, G(-1)), inv(pib))), G(F(p + 1 - 2*a, p))]
    i1 = newton_min(charpoly(c, pi, pib))
    d = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
    return p, d, Sp, L, err, val(lamq), i2, i1
if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    ps = [p for p in range(lo, hi) if p % 8 == 1 and isprime(p)]
    with Pool(7) as pool: res = pool.map(job, ps, chunksize=2)
    bad = {'G1': 0, 'I2': 0, 'I1': 0, 'v4': 0, 'num': 0}
    for p, d, Sp, L, err, vl, i2, i1 in res:
        if err > 1e-5: bad['num'] += 1
        if (vl == 2) != (d == 1) or (d == 0 and vl < 3): bad['G1'] += 1
        if i2 < 2.5: bad['I2'] += 1
        if i1 < 5: bad['I1'] += 1
        vs = 99 if Sp == 0 else v2i(Sp)
        if (vs == 4) != (d == 1): bad['v4'] += 1
    print('primes p = 1 (8) in [%d, %d): %d ; failures %s ; max rounding err %.1e' % (lo, hi, len(res), bad, max(r[4] for r in res)))
    pickle.dump(res, open('big_%d_%d.pkl' % (lo, hi), 'wb'))
