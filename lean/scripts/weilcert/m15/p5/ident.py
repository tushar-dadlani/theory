from fractions import Fraction as Fr
L0=[(Fr(2),1,0,Fr(1,2)),(Fr(-2),-1,0,Fr(0))]
def dl(L):
    out=[]
    for q,s,d,a in L:
        out.append((q*s*a,s,d,a)); out.append((-q*s,s,d+1,a+1))
    return out
Ls=[L0]
for k in range(6): Ls.append(dl(Ls[-1]))
def poly(L):
    p={}
    for q,s,d,a in L: p[d]=p.get(d,0)+q
    return {d:c for d,c in p.items() if c!=0}
P=[poly(L) for L in Ls]
for k,p in enumerate(P): print(k,len(Ls[k]),dict(sorted(p.items())))
# E_c^(k)(0)*e^lam as poly in lam: E_c' = c E_c - lam E_{c+1}
def Ek(c,k):
    L=[(Fr(1),0,c)]  # (coef, d, a)
    for _ in range(k):
        n=[]
        for q,d,a in L: n.append((q*a,d,a)); n.append((-q,d+1,a+1))
        L=n
    p={}
    for q,d,a in L: p[d]=p.get(d,0)+q
    return p
def add(p,q,s=1):
    r=dict(p)
    for d,c in q.items(): r[d]=r.get(d,0)+s*c
    return {d:c for d,c in r.items() if c!=0}
def shift(p,k,c): return {d+k:v*c for d,v in p.items()}
def phik(k): return add(shift(Ek(Fr(9,4),k),2,1), shift(Ek(Fr(5,4),k),1,Fr(-3,2)))
print("phi'(0)",phik(1)); print("phi'''(0)",phik(3))
# linear solve target = sum x_k P_k, k=1..5, exact via Gaussian elimination over degrees 0..5
import itertools
def solve(t):
    # unknowns x1..x5 ; equations per degree 0..5
    A=[[P[k].get(d,Fr(0)) for k in range(1,6)]+[t.get(d,Fr(0))] for d in range(6)]
    # gaussian
    rows=A; n=5; piv=[]
    r=0
    for c in range(n):
        pr=next((i for i in range(r,len(rows)) if rows[i][c]!=0),None)
        if pr is None: continue
        rows[r],rows[pr]=rows[pr],rows[r]
        rows[r]=[v/rows[r][c] for v in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]!=0:
                f=rows[i][c]; rows[i]=[a-f*b for a,b in zip(rows[i],rows[r])]
        piv.append(c); r+=1
    incons=[row for row in rows[r:] if row[-1]!=0]
    x=[Fr(0)]*5
    for i,c in enumerate(piv): x[c]=rows[i][-1]
    return x,incons
for name,t,val in [('n1',{1:Fr(1),0:Fr(-1,4)},Fr(1,8)),('c1',phik(1),0),('c3',phik(3),0)]:
    x,inc=solve(t)
    v=sum(x[k-1]*Fr(-1,2**k) for k in range(1,6))
    print(name,"x=",x,"inconsistent" if inc else "ok"," value",v," expected",val)
