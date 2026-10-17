import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
X, Y, c, z = V(0), V(1), V(2), V(3)
POWSTEP = eqv_proof(["X", "Y", "c", "z"], mul(mul(X, Y), mul(c, z)), mul(mul(X, c), mul(Y, z)), "  ")
src = open(sys.argv[1]).read()
for k, vv in dict(POWSTEP=POWSTEP).items():
    src = src.replace("@@" + k + "@@", vv)
open(sys.argv[2], 'w').write(src)
