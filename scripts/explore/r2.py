"""R2 probe: is t_n = (A(n) - 2B(n))/2 an exact linear combination (fixed coefficients for all n) of
counts of reduced primitive binary quadratic forms of discriminant -c*n, bucketed by (a mod m, c mod m)?
Consistency is tested by elimination over F_P (P = 2^61 - 1): rank[X] == rank[X | y]."""
import math, sys
from collections import Counter
from arith import *
P = (1 << 61) - 1
def reduced_forms(D):
    out = []
    for a in range(1, math.isqrt(-D // 3) + 1):
        for b in range(-a + 1, a + 1):
            if (b*b - D) % (4*a): continue
            c = (b*b - D) // (4*a)
            if c < a or (c == a and b < 0): continue
            if math.gcd(math.gcd(a, abs(b)), c) != 1: continue
            out.append((a, b, c))
    return out
def feats(n, cs, m):
    f = [1]
    for cD in cs:
        h = Counter((a % m, c % m) for a, b, c in reduced_forms(-cD*n))
        f += [h[(r, s)] for r in range(m) for s in range(m)]
    return f
def rank(rows):
    rows = [[x % P for x in r] for r in rows]; r = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]; inv = pow(rows[r][c], P - 2, P)
        rows[r] = [x * inv % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [(x - f*y) % P for x, y in zip(rows[i], rows[r])]
        r += 1
    return r
def probe(label, ns, cs, m):
    X = []; Y = []
    for n in ns:
        A, B = tunnell(n); t = (A - 2*B) // 2
        x = feats(n, cs, m); X.append(x); Y.append(x + [t])
    rx, ry = rank(X), rank(Y)
    print('%-34s D=-%s n, mod %d: %d samples, %d features, rank %d, augmented %d -> %s'
          % (label, cs, m, len(ns), len(X[0]), rx, ry, 'CONSISTENT' if rx == ry and rx < len(ns) else 'no'))
sq = lambda n: len(set(factor(n))) == len(factor(n))
fam = [n for n in range(3, 4000, 2) if sq(n) and all(p % 8 == 3 for p in factor(n))]
allodd = [n for n in range(3, 2500, 2) if sq(n) and n % 8 in (1, 3)]
for cs in ([4], [8], [16], [32], [4, 8], [8, 32], [4, 8, 16, 32]):
    for m in (4, 8):
        probe('products of p = 3 (8)', fam, cs, m)
for cs in ([8], [4, 8], [4, 8, 16, 32]):
    probe('all odd squarefree n = 1,3 (8)', allodd, cs, 8)
