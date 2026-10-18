import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
ONE, ZERO = ('one',), ('zero',)
c, a, b, g, h = VV(5)
CMR = eqv_proof(["c", "a", "b", "g", "h"],
                add(add(mul(c, a), neg(mul(c, b))), neg(mul(mul(c, g), h))),
                mul(c, add(add(a, neg(b)), neg(mul(g, h)))), "  ")
z, h, a = VV(3)
AFF = eqv_proof(["z", "h", "a"],
                add(add(neg(mul(add(add(z, h), ONE), a)), neg(neg(mul(add(z, ONE), a)))),
                    neg(mul(neg(mul(ONE, a)), h))),
                ZERO, "  ", tac="fun v => by qringc")
c, E, g = VV(3)
ASC = eqv_proof(["c", "E", "g"], mul(c, mul(E, g)), mul(mul(c, E), g), "  ")
A, B, C = VV(3)
TEL = eqv_proof(["A", "B", "C"], add(add(A, neg(B)), add(C, neg(A))), add(C, neg(B)), "  ")
z, h, c, a = VV(4)
AFFC = eqv_proof(["z", "h", "c", "a"],
                add(add(neg(mul(add(add(z, h), c), a)), neg(neg(mul(add(z, c), a)))),
                    neg(mul(neg(a), h))),
                ZERO, "  ", tac="fun v => by qringc")
src = open(sys.argv[1]).read()
for k_, vv in dict(CMR=CMR, AFF=AFF, ASC=ASC, TEL=TEL, AFFC=AFFC).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
