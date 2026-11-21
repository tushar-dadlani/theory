"""Exact mirror (Fractions) of the fast checker CxPhiFast (W952): blocks, addition formulas, split Weierstrass sum."""
import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/p15')
from mirror import *
def pyLin(c,lo,hi): return c*lo if c>=0 else c*hi
def mulLo(aL,aH,bL,bH): return pyLin(aL,bL,bH)+pyLin(bL,aL,aH)-aL*bL
def mulHi(aL,aH,bL,bH): return -mulLo(aL,aH,-bH,-bL)
def wsLB0(d,s,K0):
    t=F(0); ok=True
    for k in range(K0+1):
        w=WH(d.P,s,psy(k)); ok=ok and (1<=w*(s+psy(k)**2)) and w>=0
        t+=rdn(d.P,invSucc(k)-(F(4*k)+1)*w)
    return t,ok
def wtLB(d,s,K0,n):
    t=F(0); ok=True
    for j in range(n):
        k=K0+j+1; w=WH(d.P,s,psy(k)); ok=ok and (1<=w*(s+psy(k)**2)) and w>=0
        t+=rdn(d.P,invSucc(k)-(F(4*k)+1)*w)
    return t,ok
def blk(d,g,xb):
    th=(d.a+d.a)*xb
    cp=cpStep(g.PB,th,d.NT); sp=spStep(g.PB,th,d.NT)
    return (rdn(d.P,cp[1][0]-d.eT),rup(d.P,cp[1][1]+d.eT),rdn(d.P,sp[1][0]-d.eT),rup(d.P,sp[1][1]+d.eT))
def chkIF(d,g,xb,B,tb,x0,x1):
    cbL,cbH,sbL,sbH=B
    r=(d.a+d.a)*x0-(d.a+d.a)*xb
    if not (0<=xb and xb<=x0 and x0<=x1 and 0<=r and abs(r)<=g.MR and abs((d.a+d.a)*x1)<=d.Mp and abs((d.a+d.a)*x0)<=d.Mp):
        return False,None
    cr=cpStep(d.P,r,g.NR); sr=spStep(d.P,r,g.NR)
    crL,crH,srL,srH=cr[1][0]-g.eR,cr[1][1]+g.eR,sr[1][0]-g.eR,sr[1][1]+g.eR
    C0L=mulLo(cbL,cbH,crL,crH)-mulHi(sbL,sbH,srL,srH)
    C0H=mulHi(cbL,cbH,crL,crH)-mulLo(sbL,sbH,srL,srH)
    S0L=mulLo(sbL,sbH,crL,crH)+mulLo(cbL,cbH,srL,srH)
    S0H=mulHi(sbL,sbH,crL,crH)+mulHi(cbL,cbH,srL,srH)
    rad=(d.a+d.a)*(x1-x0)
    CL,CH,SL,SH=C0L-rad,C0H+rad,S0L-rad,S0H+rad
    s2L,s2H=x0*x0,x1*x1; UL=encLo(x0,x1,SL); UH=encHi(x0,x1,SH)
    h=invSucc(1); wl=WL(d.P,s2H,h); wh=WH(d.P,s2L,h)
    o1=1<=wh*(s2L+h*h) and wl*(s2H+h*h)<=1 and wl>=0 and wh>=0
    w,o2=wsLB0(d,s2L,g.K0)
    o3=True; xal=F(0); xah=F(0); xbl=F(0); xbh=F(0)
    for (py,E,Cc,c) in d.L:
        wlj=WL(d.P,s2H,py); whj=WH(d.P,s2L,py)
        o3=o3 and (invSucc(0)<=F((E+1)**2)*py*py) and 1<=whj*(s2L+py*py) and wlj*(s2H+py*py)<=1 and wlj>=0 and whj>=0
        xal+=pyLin(c*-py,wlj,whj); xah+=-pyLin(-(c*-py),wlj,whj)
        xbl+=pyLin(-c,wlj,whj); xbh+=-pyLin(c,wlj,whj)
    pl=mulLo(d.eL,d.eH,wl,wh); ph=mulHi(d.eL,d.eH,wl,wh)
    Alo=rdn(d.P,pl+xal); Ahi=rup(d.P,ph+xah); Blo=rdn(d.P,2*pl+xbl); Bhi=rup(d.P,2*ph+xbh)
    lb=(d.c0L+(w+tb))+(mulLo(Alo,Ahi,CL,CH)+mulLo(Blo,Bhi,UL,UH))
    return (o1 and o2 and o3 and d.eps<=lb), lb
def chkB(d,g,k,x,xs):
    """block start x, further breakpoints xs; returns (ok, min lb)"""
    if not (0<=x and abs((d.a+d.a)*x)<=d.M): return False,None
    tb,ok=wtLB(d,x*x,g.K0,d.K-g.K0)
    if not ok: return False,None
    B=blk(d,g,x); dl=invSucc(k)+invSucc(k); pts=[x]+xs; m=None
    for i in range(len(pts)-1):
        o,lb=chkIF(d,g,x,B,tb,pts[i],pts[i+1]+dl)
        if not o: return False,(i,lb)
        m=lb if m is None else min(m,lb)
    return True,m
class G: pass
