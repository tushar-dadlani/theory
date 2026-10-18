import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
A0, A1, B0, B1, F, G, h = VV(7)
DU = eqv_proof(["A0", "A1", "B0", "B1", "F", "G", "h"], mul(add(F, neg(G)), h),
               add(add(neg(add(add(A1, neg(A0)), neg(mul(F, h)))), add(add(B1, neg(B0)), neg(mul(G, h)))),
                   add(add(A1, neg(B1)), neg(add(A0, neg(B0))))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(DU=DU).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
