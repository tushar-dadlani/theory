"""Exact evaluation of Cc3 (BSDp5Gen3) and table choice."""
import math, sys
from fractions import Fraction as F
from cert import an
iq17=F(90033,100000); ilo17=F(90025,100000); E117=F(36788,100000); qhf=F(1,2); qbU=F(11108,10000)
eHi=F(27183,10000)

def T1lo(p,m): return (p*ilo17/(m+1))*(1-qbU*(m+1)/p)
def hd3(p,r,d,j,m,P=None):
    n=m+1
    U=iq17*p/(m+1)
    if P is None: P=r**n
    if d<0:
        return -(-d)*(j*U*P + E117**(j+1)*U*(P+U*P))
    return d*(F(j,2)+qhf)*T1lo(p,m) - d*qhf*eHi**j*P

def choose(p,r,N,usepos):
    tb=[]
    rf=float(r)
    for n in range(2,N+2):
        a=an(p,n)
        if a==0: continue
        m=n-1
        P=F(rf**n)  # float approx for choosing
        if a<0:
            best=max(range(0,25),key=lambda j: float(hd3(p,r,a,j,m,P)))
            tb.append((n,a,best))
        elif usepos:
            best=max(range(0,25),key=lambda j: float(hd3(p,r,a,j,m,P)))
            if float(hd3(p,r,a,best,m,P))>1e-6:
                tb.append((n,a,best))
    return tb

def Cc3(p,a,b,tb,F0,N):
    r=F(a,a+b+1); Kt=F(a+b+1,b+1)
    L=F0
    rp=r
    d=dict((n,(dd,j)) for n,dd,j in tb)
    pw=r
    for m in range(1,N+1):
        pw*=r  # r^(m+1)
        if m+1 in d:
            dd,j=d[m+1]
            L+=hd3(p,r,dd,j,m,pw)
    At=6*E117*2*p*iq17
    return L - Kt*At*r**(N+2)

def F0g(p,r,A,eps,E2): return (A+qhf)*(p*ilo17*eps) - qhf*E2*r

if __name__=="__main__":
    p=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3]); N=int(sys.argv[4]); usepos=sys.argv[5]=='1'
    A=F(sys.argv[6]); eps=F(sys.argv[7]); E2=F(sys.argv[8])
    r=F(a,a+b+1)
    print("r ok", r > math.exp(-1.1106/p), "eps ok", eps< math.exp(-1.1108/p), "E2 ok", E2>math.exp(2*A))
    tb=choose(p,r,N,usepos)
    F0=F0g(p,r,A,eps,E2)
    print("F0",float(F0),"rows",len(tb))
    print("Cc3",float(Cc3(p,a,b,tb,F0,N)))
    print(tb)
