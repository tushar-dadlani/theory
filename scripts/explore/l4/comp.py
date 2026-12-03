"""Zhao 2001 Thm 1 (as restated by Rhoades): n = p_1...p_k, all p_i = 1 (8):
v2(L/Omega_n) >= 2k, '=' iff delta(n) odd and G(n) odd.  In our normalisation S_n = 4 L/Omega_n: v2(S_n) >= 2k+2."""
import sys, itertools
from multiprocessing import Pool
sys.path.insert(0, '/shared/repos/theory/scripts/explore')
from arith import S, isprime, leg, rankF2
from zhao import primary
def delta(p):
    a, b = primary(p); return 1 if (p % 16 == 1) != (b % 8 == 0) else 0
def godd(ps):
    k = len(ps)
    L = [[int(i != j and leg(ps[j], ps[i]) == -1) for j in range(k)] for i in range(k)]
    for i in range(k): L[i][i] = sum(L[i]) % 2
    return rankF2(L) == k - 1
def job(ps):
    n = 1
    for q in ps: n *= q
    s = S(n); v = 99 if s == (0, 0) else min(x for x in [(lambda m: (len(bin(m & -m)) - 3) if m else 99)(c) for c in s])
    return ps, n, s, v
if __name__ == '__main__':
    P = [p for p in range(17, 3000) if p % 8 == 1 and isprime(p)]
    jobs = [c for c in itertools.combinations(P, 2) if c[0]*c[1] < int(sys.argv[1])]
    jobs += [c for c in itertools.combinations(P, 3) if c[0]*c[1]*c[2] < int(sys.argv[2])]
    with Pool(7) as pool: res = pool.map(job, jobs, chunksize=2)
    tab = {}; bad = []
    for ps, n, s, v in res:
        k = len(ps); dn = sum(delta(q) for q in ps) % 2; g = godd(ps)
        pred_eq = (dn == 1 and g)
        ok = (v >= 2*k + 2) and ((v == 2*k + 2) == pred_eq)
        key = (k, pred_eq, v - 2*k - 2 if v < 99 else 'S=0'); tab[key] = tab.get(key, 0) + 1
        if not ok: bad.append((ps, s, v, dn, g))
    for kk in sorted(tab, key=str): print(kk, tab[kk])
    print('n tested', len(res), 'violations', len(bad), bad[:10])
