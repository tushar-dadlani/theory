import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
D, W, T, C, X1, X2, I, Y1, Y2, J = VV(10)
lhs = add(add(mul(add(add(D, W), neg(mul(add(T, C), X2))), I), mul(Y2, J)),
          neg(add(mul(add(D, neg(mul(T, X1))), I), mul(Y1, J))))
lhs2 = add(add(mul(add(add(D, mul(C, X1)), neg(mul(add(T, C), X2))), I), mul(Y2, J)),
           neg(add(mul(add(D, neg(mul(T, X1))), I), mul(Y1, J))))
rhs = add(mul(neg(mul(add(T, C), I)), add(X2, neg(X1))), mul(J, add(Y2, neg(Y1))))
FSTEP = eqv_proof(["D", "T", "C", "X1", "X2", "I", "Y1", "Y2", "J"],
                  lhs2.__class__ and lhs2, rhs, "  ") if False else None
D, T, C, X1, X2, I, Y1, Y2, J = VV(9)
lhs2 = add(add(mul(add(add(D, mul(C, X1)), neg(mul(add(T, C), X2))), I), mul(Y2, J)),
           neg(add(mul(add(D, neg(mul(T, X1))), I), mul(Y1, J))))
rhs = add(mul(neg(mul(add(T, C), I)), add(X2, neg(X1))), mul(J, add(Y2, neg(Y1))))
FSTEP = eqv_proof(["D", "T", "C", "X1", "X2", "I", "Y1", "Y2", "J"], lhs2, rhs, "  ")
D, P, T, X, I, Y, J = VV(7)
LIM = eqv_proof(["D", "P", "T", "X", "I", "Y", "J"],
                add(add(mul(add(D, neg(mul(T, X))), I), mul(Y, J)), neg(mul(P, I))),
                add(add(mul(add(D, neg(P)), I), mul(neg(mul(T, X)), I)), mul(Y, J)), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(FSTEP=FSTEP, LIM=LIM).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
