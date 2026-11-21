"""Exact mirror (Python Fractions) of the Lean checker in CxPhiChk/CxPhiCover (move 11, W940-W941)."""
from fractions import Fraction as F
import math, sys
def floordiv(a,b): return a//b
def rdn(P,q): return F(math.floor(q*2**P),2**P)
def rup(P,q): return F(-math.floor(-q*2**P),2**P)
def qinvS(h): return 1/h if h>0 else F(0)
def invSucc(n): return F(1,n+1)
def tm(q,k):
    r=F(1)
    for i in range(k): r=r*q*invSucc(i)
    return r
def cpStep(P,q,K):
    st=((F(1),F(1)),(F(1),F(1)))
    for k in range(K):
        tl=rdn(P,rdn(P,st[0][0]*q*invSucc(2*k))*q*invSucc(2*k+1))
        th=rup(P,rup(P,st[0][1]*q*invSucc(2*k))*q*invSucc(2*k+1))
        if (k+1)%2==0: st=((tl,th),(rdn(P,st[1][0]+tl),rup(P,st[1][1]+th)))
        else: st=((tl,th),(rdn(P,st[1][0]-th),rup(P,st[1][1]-tl)))
    return st
def spStep(P,q,K):
    t1=tm(q,1); st=((t1,t1),(t1,t1))
    for k in range(K):
        tl=rdn(P,rdn(P,st[0][0]*q*invSucc(2*k+1))*q*invSucc(2*k+2))
        th=rup(P,rup(P,st[0][1]*q*invSucc(2*k+1))*q*invSucc(2*k+2))
        if (k+1)%2==0: st=((tl,th),(rdn(P,st[1][0]+tl),rup(P,st[1][1]+th)))
        else: st=((tl,th),(rdn(P,st[1][0]-th),rup(P,st[1][1]-tl)))
    return st
def psy(k): return -(F(2*k)+invSucc(1))
def WH(P,s,py): return rup(P,qinvS(s+py*py))
def WL(P,s,py): return rdn(P,qinvS(s+py*py))
def encLo(PL,PU,cL): return PL*cL if cL>=0 else PU*cL
def encHi(PL,PU,cH): return -encLo(PL,PU,-cH)
class D: pass
def wsLB(d,s2L):
    t=F(0); ok=True
    for k in range(d.K+1):
        w=WH(d.P,s2L,psy(k)); ok=ok and (1<=w*(s2L+psy(k)**2)) and w>=0
        t+=rdn(d.P,invSucc(k)-(F(4*k)+1)*w)
    return t,ok
def xaLB(d,s2L,s2H,CL,CH,UL,UH):
    t=F(0); ok=True
    for (py,E,C,c) in d.L:
        wl=WL(d.P,s2H,py); wh=WH(d.P,s2L,py)
        ok=ok and (invSucc(0)<=F((E+1)**2)*py*py) and 1<=wh*(s2L+py*py) and wl*(s2H+py*py)<=1 and wl>=0 and wh>=0
        if c>=0: t+=rdn(d.P,c*encLo(wl,wh,(-py)*CL-UH))
        else: t+=rdn(d.P,c*encHi(wl,wh,(-py)*CH-UL))
    return t,ok
def pole(d,s2L,s2H,CL,UL):
    h=invSucc(1); wl=WL(d.P,s2H,h); wh=WH(d.P,s2L,h)
    ok=1<=wh*(s2L+h*h) and wl*(s2H+h*h)<=1 and wl>=0 and wh>=0
    return rdn(d.P,encLo(d.eL,d.eH,rdn(d.P,encLo(wl,wh,CL+2*UL)))),ok
def LB(d,s2L,s2H,CL,CH,UL,UH):
    p,o1=pole(d,s2L,s2H,CL,UL); w,o2=wsLB(d,s2L); x,o3=xaLB(d,s2L,s2H,CL,CH,UL,UH)
    return p+(d.c0L+(w+x)), (o1 and o2 and o3)
def chkI(d,x0,x1):
    if not (0<=x0 and x0<=x1): return False,None
    th=(d.a+d.a)*x0; r=(d.a+d.a)*(x1-x0)
    if not (abs(th)<=d.M and abs((d.a+d.a)*x1)<=d.Mp and abs(th)<=d.Mp): return False,None
    cp=cpStep(d.P,th,d.NT); sp=spStep(d.P,th,d.NT)
    CL=cp[1][0]-d.eT-r; CH=cp[1][1]+d.eT+r; SL=sp[1][0]-d.eT-r; SH=sp[1][1]+d.eT+r
    lb,ok=LB(d,x0*x0,x1*x1,CL,CH,encLo(x0,x1,SL),encHi(x0,x1,SH))
    return (ok and d.eps<=lb), lb
def chk0(d,k):
    dl=invSucc(k)+invSucc(k)
    if not abs((d.a+d.a)*dl)<=d.Mp: return False,None
    lb,ok=LB(d,F(0),dl*dl,1-(d.a+d.a)*dl,F(1),-dl,dl)
    return (ok and d.eps<=lb), lb
def Rh(d,T): return rup(d.P,(1+2*T)*qinvS(T*T+invSucc(1)**2))
def Rb(d,T,py): return rup(d.P,(-py+T)*qinvS(T*T+py*py))
def tail(d,T):
    rh=Rh(d,T); w,ok=wsLB(d,T*T)
    ok=ok and T>=0 and (1+2*T)<=rh*(T*T+invSucc(1)**2) and 2<=rh*(T+T) and rh>=0
    xt=F(0)
    for (py,E,C,c) in d.L:
        rb=Rb(d,T,py); ok=ok and invSucc(0)<=F((E+1)**2)*py*py and (-py+T)<=rb*(T*T+py*py) and 1<=rb*(T+T) and rb>=0
        xt+=rdn(d.P,-(abs(c)*rb))
    lb=rdn(d.P,-(d.eH*rh))+(d.c0L+(w+xt))
    return (ok and d.eps<=lb), lb
