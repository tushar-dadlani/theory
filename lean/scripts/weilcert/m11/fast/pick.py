import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/fast')
from mirror2 import *
exec(open('/home/dev/pureport/port308/weil/m11/fast/p15par.py').read())
bp=[F(l) for l in open('/home/dev/pureport/port308/weil/m11/p15/bp.txt').read().split()]
k=2**20-1
def q(x): return f"⟨{x.numerator}, {x.denominator}, by decide⟩"
for c in [60,120,170]:
    pts=bp[20*c:20*c+21]
    res=[]
    for K0 in [10,20]:
        g=G(); g.K0=K0; g.NR=16; g.MR=1; g.eR=F(1,2**40)
        res.append(chkB(d,g,k,pts[0],pts[1:])[0])
    print(c,float(pts[0]),float(pts[-1]),res)
    if all(res): print("LIST",c,"["+", ".join(q(x) for x in pts)+"]")
