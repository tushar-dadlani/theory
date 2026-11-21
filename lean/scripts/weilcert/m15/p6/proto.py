# prototype of the grid certificate: G = quadratic form in P^(k); Lipschitz via crude cell bounds
import mpmath as mp, sys
mp.mp.dps=30
F=mp.mpf
LAM=[mp.pi*(m+1)**2 for m in range(3)]
def dl(L):  # derivative of list of (q,d,a): q lam^d e^{a t - lam e^t}
    out={}
    for (d,a),q in L.items():
        out[(d,a)]=out.get((d,a),0)+q*a
        out[(d+1,a+1)]=out.get((d+1,a+1),0)-q
    return out
L0={(2,F(9)/4):F(1),(1,F(5)/4):F(-3)/2}
LS=[L0]
for k in range(9): LS.append(dl(LS[-1]))
def val(L,t):  # value and abs-sum (cell bound uses e^{a h})
    s=0
    for m in range(3):
        lam=LAM[m]
        for (d,a),q in L.items(): s+=q*lam**d*mp.e**(a*t-lam*mp.e**t)
    return s
def absb(L,t,h):
    s=0
    for m in range(3):
        lam=LAM[m]
        for (d,a),q in L.items(): s+=abs(q)*lam**d*mp.e**(a*(t+h)-lam*mp.e**t)
    return s
def tail(L):  # crude tail m>=3: sum |q| lam^d e^{-lam/2} * e^{-lam3/2}... use exact-ish
    return sum(abs(q)*sum(LAM3**d*mp.e**(-LAM3) for LAM3 in [mp.pi*(m+1)**2 for m in range(3,6)]) for (d,a),q in L.items())
# quadratic forms: list of (coef, s, i, j): coef t^s P^(i) P^(j)
def dq(Gf):
    out=[]
    for (c,s,i,j) in Gf:
        if s>0: out.append((c*s,s-1,i,j))
        out.append((c,s,i+1,j)); out.append((c,s,i,j+1))
    return out
E=[(1,0,0,1),(1,1,1,1),(-1,1,0,2)]
GS=[E]
for k in range(4): GS.append(dq(GS[-1]))
def Gval(Gf,t,P): return sum(c*t**s*P[i]*P[j] for (c,s,i,j) in Gf)
def Gabs(Gf,t,S): return sum(abs(c)*t**s*S[i]*S[j] for (c,s,i,j) in Gf)
def run(g,a,b,h0,fac=1.0):
    t=F(a); n=0; Gf=GS[g]; Gd=GS[g+1]
    while t<b:
        P=[val(LS[k],t) for k in range(8)]
        gv=Gval(Gf,t,P)
        # choose h adaptively: largest h (halving) with gv >= Lip*h
        h=F(h0)
        while True:
            S=[absb(LS[k],t,h)+tail(LS[k]) for k in range(8)]
            Lp=Gabs(Gd,t+h,S)
            if gv*fac>=Lp*h: break
            h/=2
            if h<1e-7: print("FAIL",t,gv); return
        n+=1; t+=h
    return n
for g,a,b in [(3,0,0.15),(0,0.1,1.2),(0,0.15,1.2),(1,0.1,1.2),(2,0.05,0.4)]:
    print("G=E^(%d) on [%g,%g]: points"%(g,a,b), run(g,a,b,0.05,0.5))
