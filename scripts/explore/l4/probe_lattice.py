"""Integrality probe: subgroup lattice.  For a prime p = 1 (8), enumerate the subgroups A of (O/p)^x
(= F_p^x x F_p^x via beta -> (beta mod pi, beta mod pibar)) that contain mu4 = <i>, either all of them
('all') or only those inside H = squares x squares ('H'), and report for each A the minimal 2-adic
valuation of the coset sums s_{gamma A} = sum_{beta in gamma A} e(beta) over all K-conjugates (exact
characteristic polynomials over Q(i) via probe_modl).  (I1) needs ord2 s_H >= 5/2.
Also flags whether A contains the decomposition group at 2, D = <i, 1+i>.

usage: python3 probe_lattice.py P [H|all]
"""
import sys, time
from collections import Counter
from probe_modl import Labels, subgroup, CosetFamily, charpolys, newton_slopes, primary

def main(p, mode='H'):
    lab = Labels(p); ip = lab.coords(0, 1)
    isq = lambda u: pow(u[0], (p - 1)//2, p) == 1 and pow(u[1], (p - 1)//2, p) == 1
    els = [(x, y) for x in range(1, p) for y in range(1, p) if mode != 'H' or isq((x, y))]
    cyc = {}
    for u in els:
        S, _ = subgroup([u, ip], p, 'p'); cyc.setdefault(frozenset(S), u)
    cl = list(cyc.items()); subs = {}
    for k, (S1, u) in enumerate(cl):
        for S2, v in cl[k:]:
            S, _ = subgroup([u, v, ip], p, 'p'); subs.setdefault(frozenset(S), [u, v, ip])
    fam = {k: CosetFamily(g, p) for k, (S, g) in enumerate(subs.items())}
    res = charpolys(p, fam, batch=12, workers=6)
    D, _ = subgroup([ip, lab.coords(1, 1)], p, 'p'); D = frozenset(D)
    a, b = primary(p); delta = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
    print('p = %d, pi = %d%+di, delta = %d, |D| = %d, D <= H: %s, subgroups: %d' %
          (p, a, b, delta, len(D), all(isq(u) for u in D), len(subs)))
    c = Counter()
    for k, (S, g) in enumerate(subs.items()):
        mn = min(s for s, _ in newton_slopes(res[k]))
        c[(len(S), str(mn), all(isq(u) for u in S), D <= S)] += 1
    print('  (|A|, min ord2 of coset sums, A <= H, D <= A): count')
    for k in sorted(c): print('  ', k, c[k])

if __name__ == '__main__':
    if len(sys.argv) < 2: print(__doc__); sys.exit(1)
    main(int(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else 'H')
