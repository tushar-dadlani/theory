import sys, json, math
from fractions import Fraction
class UQ:
    __slots__=('n','d')
    def __init__(s,n,d=1):
        if isinstance(n,UQ): s.n,s.d=n.n,n.d; return
        if isinstance(n,Fraction): s.n,s.d=n.numerator,n.denominator; return
        s.n,s.d=int(n),int(d)
    def _c(o): return o if isinstance(o,UQ) else UQ(o)
    def __add__(a,b): b=UQ._c(b); return UQ(a.n*b.d+b.n*a.d,a.d*b.d)
    __radd__=__add__
    def __neg__(a): return UQ(-a.n,a.d)
    def __sub__(a,b): return a+(-UQ._c(b))
    def __rsub__(a,b): return UQ._c(b)+(-a)
    def __mul__(a,b): b=UQ._c(b); return UQ(a.n*b.n,a.d*b.d)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=UQ._c(b); return a*UQ(b.d,b.n) if b.n>0 else a*UQ(-b.d,-b.n)
    def __rtruediv__(a,b): return UQ._c(b)/a
    def __pow__(a,k):
        r=UQ(1)
        for _ in range(k): r=r*a
        return r
    def v(a): return Fraction(a.n,a.d)
    def __lt__(a,b): return a.v()<UQ._c(b).v()
    def __le__(a,b): return a.v()<=UQ._c(b).v()
    def __gt__(a,b): return a.v()>UQ._c(b).v()
    def __ge__(a,b): return a.v()>=UQ._c(b).v()
    def __eq__(a,b): return a.v()==UQ._c(b).v()
    def __abs__(a): return UQ(abs(a.n),a.d)
    def __float__(a): return float(a.v())
    def __hash__(a): return hash(a.v())
MAX=[0]
import sys; sys.path.insert(0,"/home/dev/pureport/port308/weil/m11/p15"); sys.path.insert(0,"/home/dev/pureport/port308/weil/m11/fast"); import mirror, mirror2, mirror3, mirror_s
def rdn(P,q):
    q=UQ._c(q); MAX[0]=max(MAX[0],q.d.bit_length(),abs(q.n).bit_length()); return UQ((q.n*2**P)//q.d,2**P)
def rup(P,q):
    q=UQ._c(q); MAX[0]=max(MAX[0],q.d.bit_length(),abs(q.n).bit_length()); return UQ(-((-q.n*2**P)//q.d),2**P)
def qinvS(h):
    h=UQ._c(h); return UQ(h.d,h.n) if h.n>0 else UQ(0)
for m in (mirror,mirror2,mirror3,mirror_s):
    m.rdn=rdn; m.rup=rup; m.qinvS=qinvS; m.F=UQ
