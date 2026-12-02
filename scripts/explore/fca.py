"""Formal concept analysis on a table from table.py: exact implications P -> t with |P| <= 2,
minimal premises, support >= 8, for the target attributes below.

usage: python3 fca.py table.json
"""
import sys, json, itertools
from collections import defaultdict
objs = {int(n): set(a) for n, a in json.load(open(sys.argv[1])).items()}
attrs = sorted(set().union(*objs.values()))
ext = {a: {n for n, s in objs.items() if a in s} for a in attrs}
allN = set(objs)

def closure(P):
    e = set(allN)
    for a in P: e &= ext[a]
    return {a for a in attrs if e and e <= ext[a]}, e

T = ['S=0', 'A=2B', 'Selmer=0', 'Selmer=2', 'v2(S)=min', 'v2(S)>min', 'Tunnell',
     'odd(S) square', 'Iskra', 'root+', 'S real', 'S imag']
cand = [a for a in attrs if not a.startswith('n%16')]
g = defaultdict(list)
for size in (0, 1, 2):
    for P in itertools.combinations(cand, size):
        c, e = closure(P)
        if len(e) < 8: continue
        for t in T:
            if t in c and t not in P and not any(
                    t in closure(Q)[0] for r in range(size) for Q in itertools.combinations(P, r)):
                g[t].append((P, len(e)))
for t in T:
    print('==> %s   (holds for %d of %d)' % (t, len(ext.get(t, ())), len(allN)))
    for P, s in sorted(g[t], key=lambda x: -x[1])[:12]:
        print('     %-55s support %d' % (' & '.join(P) or '(always)', s))
eq = lambda a, b: ext.get(a, set()) == ext.get(b, set())
print('Selmer=0 <-> v2(S)=min :', eq('Selmer=0', 'v2(S)=min'))
print('S=0 <-> A=2B           :', eq('S=0', 'A=2B'))
print('v2(S)<min occurrences  :', len(ext.get('v2(S)<min', ())))
for par in ('odd n', 'even n'):
    if par in ext:
        E_ = ext[par]
        print('[%s] %d objects; Selmer=0 <-> v2=min: %s; Tunnell always: %s' % (par, len(E_),
              all(('Selmer=0' in objs[n]) == ('v2(S)=min' in objs[n]) for n in E_),
              all('Tunnell' in objs[n] for n in E_)))
