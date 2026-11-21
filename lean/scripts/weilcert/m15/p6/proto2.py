import math,sys
pi=math.pi
NT=int(sys.argv[1]) if len(sys.argv)>1 else 3
LAM=[pi*(m+1)**2 for m in range(NT)]
def dl(L):
    out={}
    for (d,a),q in L.items():
        out[(d,a)]=out.get((d,a),0)+q*a
        out[(d+1,a+1)]=out.get((d+1,a+1),0)-q
    return out
L0={(2,2.25):1.0,(1,1.25):-1.5}
LS=[L0]
for k in range(9): LS.append(dl(LS[-1]))
def val(L,t): return sum(q*lam**d*math.exp(a*t-lam*math.exp(t)) for lam in LAM for (d,a),q in L.items())
def absb(L,t,h): return sum(abs(q)*lam**d*math.exp(a*(t+h)-lam*math.exp(t)) for lam in LAM for (d,a),q in L.items())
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
def run(g,a,b,hmax,fac):
    t=a; n=0; Gf=GS[g]; Gd=GS[g+1]; hmin=1
    while t<b:
        P=[val(LS[k],t) for k in range(8)]
        gv=Gval(Gf,t,P); h=hmax
        while True:
            S=[absb(LS[k],t,h) for k in range(8)]
            Lp=Gabs(Gd,t+h,S)
            if gv*fac>=Lp*h: break
            h/=2
            if h<1e-6: return ("FAIL",t,gv,Lp)
        n+=1; t+=h; hmin=min(h,hmin)
        if n>20000: return ("TOO MANY",t)
    return n,hmin
if __name__=="__main__":
    for g,a,b in [(3,0,0.12),(3,0,0.15),(0,0.1,1.0),(0,0.12,1.0),(1,0.1,1.0),(2,0.1,1.0)]:
        print("G=E^(%d) on [%g,%g]:"%(g,a,b), run(g,a,b,0.05,0.9),flush=True)
