"""Numerics for docs/rank0_p1mod8_scoping.md (pure Python, about 1 minute).

For the primes p = 1 (mod 8) below 10^5: the Zhao family {p != x^2 + 32 y^2}, the Barrucand-Cohn
test (-4)^((p-1)/8) != 1 mod p, the non-residuacity of 1 + i and of 1 + sqrt 2, the residue
classes of Razar's criterion, and Tunnell's counts a(p) = #{x^2+2y^2+8z^2 = p},
b(p) = #{x^2+2y^2+32z^2 = p} (L(E_p,1) != 0 iff a(p) != 2 b(p), Tunnell 1983).
"""
import math, sys
from collections import Counter
N=100000
sieve=[True]*N; sieve[0]=sieve[1]=False
for i in range(2,int(N**.5)+1):
    if sieve[i]:
        for j in range(i*i,N,i): sieve[j]=False
P=[p for p in range(N) if sieve[p] and p%8==1]
x32=set()
for x in range(1,int(N**.5)+1):
    for y in range(1,int((N/32)**.5)+1):
        v=x*x+32*y*y
        if v<N: x32.add(v)
zhao={p for p in P if p not in x32}
bc={p for p in P if pow(-4%p,(p-1)//8,p)!=1}
def sqrtm1(p):
    for a in range(2,p):
        if pow(a,(p-1)//2,p)==p-1: return pow(a,(p-1)//4,p)
def hz(p):
    i=sqrtm1(p)
    return pow((1+i)%p,(p-1)//2,p)!=1 and pow((1-i)%p,(p-1)//2,p)!=1
hzs={p for p in P if hz(p)}
def sqrt2(p):
    for w in range(2,p):
        if w*w%p==2: return w
def hz2(p):
    w=sqrt2(p)
    return pow((1+w)%p,(p-1)//2,p)!=1 and pow((1-w)%p,(p-1)//2,p)!=1
hz2s={p for p in P if hz2(p)}
q4={p for p in P if pow(2,(p-1)//4,p)==p-1}
m9={p for p in P if p%16==9}
print("primes 1 mod 8 <1e5:",len(P),"zhao:",len(zhao),"bc==zhao",bc==zhao,"hz==zhao",hzs==zhao,"hz2==zhao",hz2s==zhao)
print("(2/p)_4=-1:",len(q4),"p=9 mod16:",len(m9),"zhao&q4",len(zhao&q4),"zhao&m9",len(zhao&m9))
r=[0]*N
for x in range(-int(N**.5)-1,int(N**.5)+2):
    for y in range(-int((N/2)**.5)-1,int((N/2)**.5)+2):
        v=x*x+2*y*y
        if v<N: r[v]+=1
def cnt(p,c):
    t=0; z=0
    while c*z*z<=p:
        t+= r[p-c*z*z]*(1 if z==0 else 2); z+=1
    return t
A={p:cnt(p,8) for p in P}; B={p:cnt(p,32) for p in P}
Lnz={p for p in P if A[p]!=2*B[p]}
print("L(E_p,1)!=0 (Tunnell):",len(Lnz),"zhao subset Lnz:",zhao<=Lnz,"Lnz minus zhao:",len(Lnz-zhao), sorted(Lnz-zhao)[:15])
def v2(n):
    n=abs(int(n)); c=0
    while n%2==0: n//=2;c+=1
    return c
print("v2(A-2B) on zhao:",Counter(v2(A[p]-2*B[p]) for p in zhao))
print("v2(A-2B) on Lnz-zhao:",Counter(v2(A[p]-2*B[p]) for p in Lnz-zhao))
print("first zhao:",sorted(zhao)[:20])
print("first non-zhao:",sorted(set(P)-zhao)[:20])
print("non-zhao with L=0:",len(set(P)-zhao-Lnz))
