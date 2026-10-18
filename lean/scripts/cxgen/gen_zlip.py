import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
ONE, ZERO = ('one',), ('zero',)
A, a, B, b = VV(4)
DS = eqv_proof(["A", "a", "B", "b"], add(add(A, a), neg(add(B, b))),
               add(add(A, neg(B)), add(a, neg(b))), "  ")
Ia, Ib, a_, b_ = VV(4)
IV = eqv_proof(["Ia", "Ib", "a", "b"], mul(mul(Ia, Ib), add(b_, neg(a_))),
               add(mul(Ia, mul(b_, Ib)), neg(mul(Ib, mul(a_, Ia)))), "  ")
P, E, I1, I0 = VV(4)
BD = eqv_proof(["P", "E", "I1", "I0"], add(mul(mul(P, E), I1), neg(mul(P, I0))),
               add(mul(mul(P, add(E, neg(ONE))), I1), mul(P, add(I1, neg(I0)))), "  ",
               tac="fun v => by qringc")
A1, B1, T1, A0, B0, T0 = VV(6)
SP = eqv_proof(["A1", "B1", "T1", "A0", "B0", "T0"],
               add(add(add(A1, B1), T1), neg(add(add(A0, B0), T0))),
               add(add(add(A1, neg(A0)), add(B1, neg(B0))), add(T1, neg(T0))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(DS=DS, IV=IV, BD=BD, SP=SP).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
