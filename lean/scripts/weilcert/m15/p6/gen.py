# generator mirroring the planned Lean checker (floats); outputs dyadic cells
import math, sys
from fractions import Fraction as Fr
pi=math.pi
def D(p):
    r=[Fr(0)]*(len(p)+1)
    for d,c in enumerate(p): r[d]+=(Fr(1,4)+d)*c; r[d+1]-=c
    return r
PK=[[Fr(0),Fr(-3,2),Fr(1)]]
for k in range(12): PK.append(D(PK[-1]))
W=[sum(abs(float(c))*2**d*math.factorial(d) for d,c in enumerate(p)) for p in PK]
TAIL=2*math.exp(-25)
T=[w*TAIL for w in W]
def pv(p,X): return sum(float(c)*X**d for d,c in enumerate(p))
def pa(p,X): return sum(abs(float(c))*X**d for d,c in enumerate(p))
def dq(Gf):
    out=[]
    for (c,s,i,j) in Gf:
        if s>0: out.append((c*s,s-1,i,j))
        out.append((c,s,i+1,j)); out.append((c,s,i,j+1))
    return out
E=[(1,0,0,1),(1,1,1,1),(-1,1,0,2)]
GS=[E]
for k in range(8): GS.append(dq(GS[-1]))
def vals(x,K):
    X=[pi*(m+1)**2*math.exp(x) for m in range(4)]
    return [sum(math.exp(-Xm)*pv(PK[k],Xm) for Xm in X) for k in range(K)]
def sups(x,h,K):
    XH=[pi*(m+1)**2*math.exp(x+h) for m in range(4)]; X=[pi*(m+1)**2*math.exp(x) for m in range(4)]
    return [sum(math.exp(-X[m])*pa(PK[k],XH[m]) for m in range(4))+T[k] for k in range(K)]
def G(Gf,x,P): return sum(c*x**s*P[i]*P[j] for (c,s,i,j) in Gf)
def Ga(Gf,x,S): return sum(abs(c)*x**s*S[i]*S[j] for (c,s,i,j) in Gf)
def lo_cell(g,x,h,r=3):
    P=vals(x,g+r+3); S=sups(x,h,g+r+4)
    gv=[G(GS[g+j],x,P) for j in range(r+1)]
    lo=gv[0]
    for j in range(1,r+1): lo+=min(0,gv[j])*h**j/math.factorial(j)
    lo-=math.exp(h/2)*Ga(GS[g+r+1],x+h,S)*h**(r+1)/math.factorial(r+1)
    return lo, gv[0]
def cover(g,a,b,target,hmax,ov,slack):
    x=Fr(a); cells=[]
    while x+0 < b:
        h=Fr(hmax)
        while True:
            lo,g0=lo_cell(g,float(x),float(h))
            if lo>=target+slack*abs(target if target else g0): break
            h/=2
            if h<Fr(1,2**20): print("FAIL",float(x)); sys.exit(1)
        cells.append((x,h)); 
        if x+h>=b: break
        x=x+h-ov
    return cells
print("T",[f"{t:.2e}" for t in T])
OV=Fr(1,2**14)
c1=cover(3,Fr(0),Fr(1,16),0.25,Fr(1,64),OV,0.2)
c2=cover(0,Fr(1,32),Fr(17,16),0.0,Fr(1,16),OV,0.2)
print(len(c1),len(c2))
open("cells.txt","w").write(repr([(str(x),str(h)) for x,h in c1])+"\n"+repr([(str(x),str(h)) for x,h in c2])+"\n")
