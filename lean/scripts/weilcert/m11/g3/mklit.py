import sys, json
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/g3')
from mirror_s import *
from gen3 import mkD, mkG
from fractions import Fraction
b=json.load(open(sys.argv[1])); cj=b['cert']
d,Y,T=mkD(cj,b['eps']); g=mkG(10)
xb=Fraction(b['blocks'][0][0]); pts=[Fraction(p) for p in b['blocks'][0][1]]
k=2**20-1; dl=invSucc(k)+invSucc(k); xe=pts[-1]+dl
tb,ok=wtLB(d,xb*xb,10,d.K-10); tb=rdn(d.P,tb); m=psFm(d.P,xb,xe,10,d.K-10); B=pzBlk(d,xb)
def q(x):
    x=Fraction(x); return "(0 : Q)" if x==0 else f"(⟨{x.numerator}, {x.denominator}, by decide⟩ : Q)"
s="import TDLean.Constructive.CxWeilT310\nset_option Elab.async false\nset_option maxHeartbeats 0\nnamespace TDLean.Constructive\nopen Q\nnamespace Cx\n"
s+=f"theorem lit_t : psChkL t310D t310G t310Y ⟨{q(B[0])}, {q(B[1])}, {q(B[2])}, {q(B[3])}⟩ {q(xb)} {q(xe)} {q(tb)} {q(m)} {k} [{', '.join(q(p) for p in [xb]+pts)}] = true := by decide +kernel\n"
s+="end Cx\nend TDLean.Constructive\n"
open('/home/dev/pureport/port308/weil/m11/g3/test_t310.lean','w').write(s)
