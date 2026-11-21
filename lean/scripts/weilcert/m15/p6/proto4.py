import math, proto2 as P2
from proto2 import *
import sys
P2.LAM[:]=[math.pi*(m+1)**2 for m in range(4)]
for _ in range(5): LS.append(dl(LS[-1]))
for _ in range(6): GS.append(dq(GS[-1]))
def runT(g,a,b,hmax,r,target):
    t=a; n=0; hmin=1; worst=1e9
    while t<b-1e-12:
        P=[val(LS[k],t) for k in range(g+r+3)]
        gv=[Gval(GS[g+j],t,P) for j in range(r+1)]
        h=min(hmax,b-t)
        while True:
            S=[absb(LS[k],t,h) for k in range(g+r+4)]
            Lr=Gabs(GS[g+r+1],t+h,S)
            lo=gv[0]
            for j in range(1,r+1): lo+=min(0,gv[j])*h**j/math.factorial(j)
            lo-=Lr*h**(r+1)/math.factorial(r+1)
            if lo>=target(t): break
            h/=2
            if h<1e-7: return ("FAIL",t,gv)
        worst=min(worst,lo); n+=1; t+=h; hmin=min(h,hmin)
    return n,hmin,worst
for t0 in [0.05,0.08,0.1]:
    print("t0",t0,"E''' >=0.3:",runT(3,0,t0,1/64,3,lambda t:0.3),"E>=0 on [t0,1]:",runT(0,t0,1.0,1/16,3,lambda t:0),flush=True)
print("E''' at 0..0.15:",[round(Gval(GS[3],t,[val(LS[k],t) for k in range(6)]),4) for t in [0,0.03,0.06,0.09,0.12,0.15]])
for k in range(6): print(k, {d:q for (d,a),q in sorted(LS[k].items())})
