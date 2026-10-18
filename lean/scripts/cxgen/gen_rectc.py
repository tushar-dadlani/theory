import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
c, z = V(0), V(1)
CZ = eqv_proof(["c", "z"], add(c, add(z, neg(c))), z, "  ")
A, B, C = V(0), V(1), V(2)
SPL = eqv_proof(["A", "B", "C"], add(A, neg(add(B, C))), add(add(A, neg(B)), neg(C)), "  ")
a, b = V(0), V(1)
BACK = eqv_proof(["a", "b"], a, add(b, add(a, neg(b))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(CZ=CZ, SPL=SPL, BACK=BACK).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
