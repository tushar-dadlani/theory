"""Exact evaluation of Cc4 (BSDp5Gen4) with rounded tables."""
import math, sys
from fractions import Fraction as F
from cert import an
iq17=F(90033,100000); ilo17=F(90025,100000); E117=F(36788,100000)
D=10**12

def tables(p,r,e0,k,M):
    eps=F(1,k+1)
    Umg=lambda m: iq17*p/(m+1)
    pw=[F(1)]
    for i in range(M+3): pw.append(pw[-1]*r)
    pe=[F(1)]
    for i in range(M+3): pe.append(pe[-1]*e0)
    U=[None]*(M+1); L=[None]*(M+1)
    U[M]=math.ceil(Umg(M)*pw[M+1]*D)
    L[M]=0
    for m in range(M-1,-1,-1):
        v=F(U[m+1],D)+F(1,m+1)*(pw[m+1]+eps*(Umg(m)*pw[m+1]))
        U[m]=math.ceil(v*D)
        w=F(L[m+1],D)+F(1,m+2)*(pe[m+2]-eps*(Umg(m+1)*pw[m+2]))
        L[m]=math.floor(w*D)
    return U,L,pw

def Cc4(p,a,b,e0,k,M,N0):
    r=F(a,a+b+1); Kt=F(a+b+1,b+1)
    U,L,pw=tables(p,r,e0,k,M)
    iLo=lambda m: p*ilo17/(m+1)
    Umg=lambda m: iq17*p/(m+1)
    Lw=iLo(0)*F(L[0],D)
    tb=[]
    for m in range(1,N0+1):
        n=m+1; d=an(p,n)
        if d==0: continue
        tb.append((n,d,0))
        if d<0: Lw+= -(-d)*(Umg(m)*F(U[m],D))
        else: Lw+= d*(iLo(m)*F(L[m],D))
    At=6*E117*2*p*iq17
    return Lw - Kt*At*pw[N0+2], Lw, U, L, tb

if __name__=="__main__":
    p=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3]); e0=F(sys.argv[4]); k=int(sys.argv[5]); N0=int(sys.argv[6])
    r=F(a,a+b+1)
    print("r ok", r > math.exp(-1.1106/p), "e0 ok", e0 < math.exp(-1.1108/p))
    C,Lw,U,L,tb=Cc4(p,a,b,e0,k,N0,N0)
    print("Cc4",float(C),"Lw",float(Lw),"rows",len(tb), "U0",U[0]/D,"L0",L[0]/D)
