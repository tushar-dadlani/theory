"""2-adic exploration of the Birch sums: v2(S_n) - 2k against the Selmer rank and quartic data.

By BSD, v2(S_n) - 2k (odd squarefree n with k prime factors, S_n != 0) should equal v2 |Sha(E_n)|.
  part 1: table of (n mod 8, Selmer rank s, excess) for odd squarefree n = 1, 3 (mod 8) below N1;
  part 2: primes p = 1 (mod 8) below N2 split by  p = x^2 + 32y^2  (equivalently ((1+i)/p)_4 = 1);
  part 3: inside the x^2 + 32y^2 branch, octic data against the outcome (no rule expected).
usage: python3 sha2.py [N1] [N2]     (defaults 4000, 20000; ~ 1-2 min)
"""
import sys, math
from collections import Counter, defaultdict
from arith import S, factor, selmer, v2, isprime

args = [int(a) for a in sys.argv[1:]]
N1 = args[0] if args else 4000
N2 = args[1] if len(args) > 1 else 20000

def rep(p, b):
    y = 0
    while b*y*y <= p:
        r = p - b*y*y; x = math.isqrt(r)
        if x*x == r: return (x, y)
        y += 1

def part1():
    tab = Counter(); ex = {}
    for n in range(3, N1, 2):
        f = factor(n)
        if len(set(f)) != len(f) or n % 8 not in (1, 3): continue
        s = S(n); val = s[0] if n % 8 == 1 else s[1]
        e = 'S=0' if val == 0 else v2(val) - 2*len(f)
        key = (n % 8, selmer(f), e); tab[key] += 1; ex.setdefault(key, []).append(n)
    print('n mod 8, Selmer rank, excess -> count, examples')
    for k in sorted(tab, key=str): print('  ', k, tab[k], ex[k][:6])

def part2():
    t = defaultdict(Counter)
    for p in range(17, N2, 8):
        if not isprime(p): continue
        s = S(p)[0]; t[rep(p, 32) is not None]['S=0' if s == 0 else 'ex%d' % (v2(s) - 2)] += 1
    print('primes p = 1 (8): p = x^2+32y^2 ? ->', {k: dict(v) for k, v in t.items()})

def part3():
    t = defaultdict(Counter)
    for p in range(17, N2, 8):
        if not isprime(p) or rep(p, 32) is None: continue
        s = S(p)[0]; tg = 'S=0' if s == 0 else 'ex%d' % (v2(s) - 2)
        t[('p%32', p % 32)][tg] += 1
        t[('2 octic', pow(2, (p - 1)//8, p) == 1 if p % 16 == 1 else None)][tg] += 1
    print('x^2+32y^2 branch:'); [print('  ', k, dict(v)) for k, v in sorted(t.items(), key=str)]

if __name__ == '__main__':
    part1(); part2(); part3()
