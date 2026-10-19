import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
ONE, ZERO = ('one',), ('zero',)
B, W = VV(2)
EX = eqv_proof(["B", "W"], add(mul(B, W), neg(B)), mul(B, add(W, neg(ONE))), "  ",
               tac="fun v => by qringc")
a, b = VV(2)
AB = eqv_proof(["a", "b"], a, add(b, add(a, neg(b))), "  ")
E, w = VV(2)
W1 = eqv_proof(["E", "w"], add(E, neg(ONE)), add(add(E, neg(add(ONE, w))), w), "  ",
               tac="fun v => by qringc")
s_, x, y, ex, ey = VV(5)
DIF = eqv_proof(["s", "x", "y", "ex", "ey"],
                add(add(mul(s_, x), neg(ex)), neg(add(mul(s_, y), neg(ey)))),
                add(mul(s_, add(x, neg(y))), neg(add(ex, neg(ey)))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(EX=EX, AB=AB, W1=W1, DIF=DIF).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
