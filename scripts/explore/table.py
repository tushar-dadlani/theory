"""Build the object/attribute table for concept analysis.

usage: python3 table.py N M out.json [E]
  all odd squarefree n < N, plus products of distinct primes = 3 (mod 8) (up to 4 primes) below M,
  plus (optional) even n = 2m for odd squarefree m < E.
  "v2(S)=min" means v2(S) = 2k (odd n) or 2k + 2 (even n), k = number of odd prime factors.
"""
import sys, json, math, itertools
from arith import *

def row(n):
    ps = factor(n); k = len(ps); s = S(n); A, B = tunnell(n); d = A - 2*B
    a = {'k=%d' % min(k, 4), 'n%%8=%d' % (n % 8), 'n%%16=%d' % (n % 16),
         'primes mod8 ' + ''.join(map(str, sorted(set(p % 8 for p in ps)))),
         'Selmer=%d' % min(selmer(ps), 4)}
    if all(p % 8 == 3 for p in ps): a.add('all p=3(8)')
    if any(p % 8 == 1 for p in ps): a.add('some p=1(8)')
    if iskra(ps): a.add('Iskra')
    if s == (0, 0): a.add('S=0')
    else:
        g = math.gcd(abs(s[0]), abs(s[1])); v = v2(g)
        a.add('v2(S)=min' if v == 2*k else ('v2(S)>min' if v > 2*k else 'v2(S)<min'))
        a.add('S real' if s[1] == 0 else ('S imag' if s[0] == 0 else 'S mixed'))
        o = g >> v
        if math.isqrt(o)**2 == o: a.add('odd(S) square')
    if d == 0: a.add('A=2B')
    if 4*math.hypot(*s) == d*d: a.add('Tunnell')
    if n % 8 in (1, 2, 3): a.add('root+')
    a.add('odd n')
    return sorted(a)

def row_even(m):
    ps = factor(m); k = len(ps); s = S_even(m); A, B = tunnell_even(m); d = A - 2*B; n = 2*m
    a = {'k=%d' % min(k, 4), 'n%%8=%d' % (n % 8), 'n%%16=%d' % (n % 16), 'even n',
         'primes mod8 ' + ''.join(map(str, sorted(set(p % 8 for p in ps)))),
         'Selmer=%d' % min(selmer_even(ps), 4)}
    if ps and all(p % 8 == 5 for p in ps): a.add('all p=5(8)')
    if s == (0, 0): a.add('S=0')
    else:
        g = math.gcd(abs(s[0]), abs(s[1])); v = v2(g)
        a.add('v2(S)=min' if v == 2*k + 2 else ('v2(S)>min' if v > 2*k + 2 else 'v2(S)<min'))
        a.add('S real' if s[1] == 0 else ('S imag' if s[0] == 0 else 'S mixed'))
        o = g >> v
        if math.isqrt(o)**2 == o: a.add('odd(S) square')
    if d == 0: a.add('A=2B')
    if math.hypot(*s) == d*d: a.add('Tunnell')
    if n % 8 in (1, 2, 3): a.add('root+')
    return sorted(a)

N, M, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
objs = {}
for n in range(3, N, 2):
    f = factor(n)
    if len(set(f)) == len(f): objs[n] = row(n)
P = [p for p in range(3, M // 33 + 1) if isprime(p) and p % 8 == 3]
for k in (1, 2, 3, 4):
    for ps in itertools.combinations(P, k):
        n = math.prod(ps)
        if n < M and n not in objs: objs[n] = row(n)
E = int(sys.argv[4]) if len(sys.argv) > 4 else 0
for m in range(1, E, 2):
    f = factor(m)
    if len(set(f)) == len(f): objs[2*m] = row_even(m)
json.dump(objs, open(out, 'w')); print(len(objs), 'objects')
