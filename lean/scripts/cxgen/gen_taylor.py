import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
F, S, X, D = VV(4)
FSD = eqv_proof(["F", "S", "X", "D"], mul(mul(F, add(S, X)), D), add(mul(mul(F, S), D), mul(mul(F, X), D)), "  ")
U, c, q, T = VV(4)
UCQT = eqv_proof(["U", "c", "q", "T"], mul(U, mul(c, mul(q, T))), mul(c, mul(U, mul(q, T))), "  ")
F, X, D, c, Y = VV(5)
FXD = eqv_proof(["F", "X", "D"], mul(mul(F, X), D), mul(F, mul(X, D)), "  ")
F, c, q, E = VV(4)
FCQE = eqv_proof(["F", "c", "q", "E"], mul(F, mul(c, mul(q, E))), mul(c, mul(q, mul(F, E))), "  ")
A, B = VV(2)
ABA = eqv_proof(["A", "B"], add(add(A, B), neg(A)), B, "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(FCQE=FCQE, ABA=ABA, FSD=FSD, UCQT=UCQT, FXD=FXD).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
