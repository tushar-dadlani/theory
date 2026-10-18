import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
c, s_, t = VV(3)
CADD = eqv_proof(["c", "s", "t"], add(mul(c, s_), mul(c, t)), mul(c, add(s_, t)), "  ")
E, X, c, H = VV(4)
src = open(sys.argv[1]).read()
for k_, vv in dict(CADD=CADD).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
