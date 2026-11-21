from proto2 import *
import sys
def runT(g,a,b,hmax,r,fac=0.9):
    # Taylor of order r at left point, remainder crude bound of G^(g+r+1) on cell
    t=a; n=0; hmin=1
    while t<b:
        P=[val(LS[k],t) for k in range(12)]
        gv=[Gval(GS[g+j],t,P) for j in range(r+1)]
        h=hmax
        while True:
            S=[absb(LS[k],t,h) for k in range(12)]
            Lr=Gabs(GS[g+r+1],t+h,S)
            lo=gv[0]; 
            for j in range(1,r+1): lo+=min(0,gv[j])*h**j/math.factorial(j)
            lo-=Lr*h**(r+1)/math.factorial(r+1)
            if lo>=(1-fac)*gv[0]: break
            h/=2
            if h<1e-6: return ("FAIL",t,gv)
        n+=1; t+=h; hmin=min(h,hmin)
        if n>20000: return ("TOO MANY",t)
    return n,hmin
for _ in range(6): GS.append(dq(GS[-1]))
for _ in range(4): LS.append(dl(LS[-1]))
for r in [1,2,3]:
  for g,a,b in [(3,0,0.12),(0,0.1,1.0),(0,0.05,1.0)]:
    print("r=%d G=E^(%d) on [%g,%g]:"%(r,g,a,b), runT(g,a,b,0.05,r),flush=True)
