"""Conjecture generator: congruences  S_n = al*h(D) + ga (mod 2^m)  between Birch sums and class numbers
h(D), D in {-n, -4n, -8n}, per family (primes / pq, n mod 8); trained on the first half, held out on the
second. Feeds docs/conjectures.md (C1-C4).  usage: python3 conj_classno.py   (~ 1 min)
"""
import sys, math, itertools; sys.path.insert(0, __import__('os').path.dirname(__file__) or '.')
from arith import S, isprime, factor
def h(D):
    c=0
    for a in range(1, math.isqrt(-D//3)+1):
        for b in range(-a+1,a+1):
            if (b*b-D)%(4*a): continue
            cc=(b*b-D)//(4*a)
            if cc<a or (cc==a and b<0) or math.gcd(math.gcd(a,abs(b)),cc)!=1: continue
            c+=1
    return c
def fams():
    P=[p for p in range(3,4000) if isprime(p)]
    yield 'p≡1(8)', [p for p in P if p%8==1], 0
    yield 'p≡3(8)', [p for p in P if p%8==3], 1
    Q=[p*q for p,q in itertools.combinations(P[:60],2) if p*q<5000]
    yield 'pq≡1(8)', sorted(n for n in Q if n%8==1), 0
    yield 'pq≡3(8)', sorted(n for n in Q if n%8==3), 1
DS=[('h(-n)',-1),('h(-4n)',-4),('h(-8n)',-8)]
for name, ns, comp in fams():
    rows=[]
    for n in ns:
        if n%4==1: dvals={'h(-4n)':h(-4*n),'h(-8n)':h(-8*n)}
        else: dvals={'h(-n)':h(-n),'h(-4n)':h(-4*n),'h(-8n)':h(-8*n)}
        rows.append((n,S(n)[comp],dvals))
    tr=[r for r in rows if r[0]<len(rows) and False] or rows[:len(rows)//2]; te=rows[len(rows)//2:]
    best=None
    for dn in rows[0][2]:
        for m in range(8,2,-1):
            M=2**m
            sol=[(al,ga) for al in range(M) for ga in range(M) if al and all((s-al*d[dn]-ga)%M==0 for n,s,d in tr)]
            if sol:
                al,ga=sol[0]; held=all((s-al*d[dn]-ga)%M==0 for n,s,d in te)
                cand=(m, dn, al, ga, held, len(tr), len(te))
                if held and (best is None or m>best[0]): best=cand
                break
    print(name, 'best held-out congruence  S ≡ al·%s + ga mod 2^m:' % (best[1] if best else '-'), best)
