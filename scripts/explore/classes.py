"""Class sums of the Birch sum by Legendre-symbol vector, and the pq reduction.

C_v = sum over a coprime to n with ((a/p_1),...,(a/p_k)) = v of kappa(4a/n);  S_n = sum_v prod(v) C_v.
Checks: (1) C_v mod 16 is a function of the Legendre data among the primes and v (k = 2, 3);
(2) not mod 32, even adding p, q mod 64 (k = 2); (3) S_p = 4i mod 32;
(4) the identity S_pq = 4 C_{++} - 4 + 2 (q/p) (S_p - S_q) and C_{++} = 5 mod 16.
"""
import math, itertools
from collections import defaultdict, Counter
from arith import *

def classes(ps):
    n = math.prod(ps); C = defaultdict(lambda: [0, 0])
    for a in range(1, n):
        if math.gcd(a, n) > 1: continue
        v = tuple(leg(a, p) for p in ps); c = kap(4*a, n)
        C[v][0] += c[0]; C[v][1] += c[1]
    return {v: tuple(x) for v, x in C.items()}

P = [p for p in range(3, 1200) if isprime(p) and p % 8 == 3]
for k, bound in ((2, 20000), (3, 30000)):
    for M, key_mod in ((16, 1), (32, 1), (32, 64)):
        det = defaultdict(set); cnt = 0
        for ps in itertools.combinations(P, k):
            n = math.prod(ps)
            if n > bound: continue
            cnt += 1; C = classes(list(ps))
            eps = tuple(leg(ps[j], ps[i]) for i in range(k) for j in range(i + 1, k))
            for v, z in C.items():
                det[(eps, v, tuple(p % key_mod for p in ps))].add(red(z, M))
        amb = sum(1 for s in det.values() if len(s) > 1)
        print('k=%d (%d tuples): C_v mod %d determined by Legendre data%s: %s (%d/%d ambiguous)'
              % (k, cnt, M, '' if key_mod == 1 else ' + p_i mod %d' % key_mod, amb == 0, amb, len(det)))
Sp = {p: S(p) for p in P}
print('S_p mod 32 over %d primes = 3 (8):' % len(P), dict(Counter(red(Sp[p], 32) for p in P)))
ok = N = 0; cpp = Counter()
for p, q in itertools.combinations(P, 2):
    if p*q > 20000: continue
    N += 1; C = classes([p, q]); e = leg(q, p); s = S(p*q)
    rhs = (4*C[(1, 1)][0] - 4 + 2*e*(Sp[p][0] - Sp[q][0]), 4*C[(1, 1)][1] + 2*e*(Sp[p][1] - Sp[q][1]))
    ok += rhs == s; cpp[red(C[(1, 1)], 16)] += 1
print('S_pq = 4C++ - 4 + 2(q/p)(S_p - S_q): %d/%d;  C++ mod 16:' % (ok, N), dict(cpp))
