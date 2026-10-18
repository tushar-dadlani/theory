import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
ONE, ZERO = ('one',), ('zero',)
a, b, c = VV(3)
DCI = eqv_proof(["a", "b", "c"], mul(add(a, neg(b)), c), add(mul(a, c), neg(mul(b, c))), "  ")
bB, rB, tB, lB, bA, rA, tA, lA, bW, rW, tW, lW = VV(12)
ASM = eqv_proof(["bB", "rB", "tB", "lB", "bA", "rA", "tA", "lA", "bW", "rW", "tW", "lW"],
    add(add(add(add(add(bB, rB), neg(tB)), neg(lB)), add(add(add(bA, rA), neg(tA)), neg(lA))),
        neg(add(add(add(bW, rW), neg(tW)), neg(lW)))),
    add(add(add(add(add(bB, rB), neg(tB)), add(add(bA, neg(tA)), neg(lA))),
            neg(add(add(bW, neg(tW)), neg(lW)))),
        add(add(rA, neg(rW)), neg(lB))), "  ")
I1, I2 = VV(2)
MC = eqv_proof(["I1", "I2"], add(add(I1, neg(I2)), neg(add(I1, neg(I2)))), ZERO, "  ",
               tac="fun v => by qringc")
src = open(sys.argv[1]).read()
for k_, vv in dict(DCI=DCI, ASM=ASM, MC=MC).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
