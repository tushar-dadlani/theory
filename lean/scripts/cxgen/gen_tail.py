import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
T, I, S, U = VV(4)
A1 = eqv_proof(["T", "I", "S", "U"], mul(neg(mul(T, I)), neg(mul(S, U))), mul(mul(T, U), mul(S, I)), "  ")
I, S, U = VV(3)
A2 = eqv_proof(["I", "S", "U"], mul(I, neg(mul(S, U))), mul(neg(U), mul(S, I)), "  ")
T, X, U = VV(3)
A3 = eqv_proof(["T", "X", "U"], mul(add(T, neg(X)), U), add(mul(T, U), neg(mul(X, U))), "  ")
c1, c2, X1, Y1, X0, Y0 = VV(6)
A4 = eqv_proof(["c1", "c2", "X1", "Y1", "X0", "Y0"],
               add(add(mul(c1, X1), mul(c2, Y1)), neg(add(mul(c1, X0), mul(c2, Y0)))),
               add(mul(c1, add(X1, neg(X0))), mul(c2, add(Y1, neg(Y0)))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(A1=A1, A2=A2, A3=A3, A4=A4).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
