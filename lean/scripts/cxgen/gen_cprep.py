import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
Fzh, Fz, Fwh, Fw, Dz, Dw, h = VV(7)
DUC = eqv_proof(["Fzh", "Fz", "Fwh", "Fw", "Dz", "Dw", "h"], mul(add(Dz, neg(Dw)), h),
                add(add(add(neg(add(add(Fzh, neg(Fz)), neg(mul(Dz, h)))), add(add(Fwh, neg(Fw)), neg(mul(Dw, h)))),
                        add(Fzh, neg(Fwh))), neg(add(Fz, neg(Fw)))), "  ")
A1, A0, g, H = VV(4)
DIFF = eqv_proof(["A1", "A0", "g", "H"], add(A1, neg(A0)), add(add(add(A1, neg(A0)), neg(mul(g, H))), mul(g, H)), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(DUC=DUC, DIFF=DIFF).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
