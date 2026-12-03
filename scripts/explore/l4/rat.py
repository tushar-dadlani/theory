"""Rational analogue of the averaging: T_p = sum_{a QR mod p} kappa(4a/p);  S'_1 = sum_{a=1}^{p-1} kappa(4a/p)."""
import sys
sys.path.insert(0, '/shared/repos/theory/scripts/explore')
from arith import kap, jacobi, isprime, S
from zhao import primary
tab = {}
for p in range(17, 6000):
    if p % 8 != 1 or not isprime(p): continue
    T = [0, 0]; A = [0, 0]
    for a in range(1, p):
        c = kap(4*a, p); A[0] += c[0]; A[1] += c[1]
        if jacobi(a, p) == 1: T[0] += c[0]; T[1] += c[1]
    a_, b_ = primary(p); ap = 2*a_
    d = 1 if (p % 16 == 1) != (b_ % 8 == 0) else 0
    k = (d, tuple(x % 32 for x in A), ap % 32 == (p+1) % 32, T[0] % 32, T[1] % 32)
    tab.setdefault((d, A[0] - (ap - 2) if True else 0), 0)
    key = (d, (A[0] - (ap-2)*1), A[1])
    tab[key] = tab.get(key, 0) + 1
    tab2 = None
    if p < 200: print(p, 'delta', d, 'S_p', S(p), "S'_1", A, 'a_p', ap, 'T_p', T)
print({k: v for k, v in list(tab.items())[:20]})
