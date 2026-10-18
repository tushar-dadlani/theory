import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
ONE, ZERO = ('one',), ('zero',)
a, b, c = VV(3)
DST = eqv_proof(["a", "b", "c"], mul(a, add(b, c)), add(mul(a, b), mul(a, c)), "  ")
z, L = VV(2)
L, = VV(1)
ZL = eqv_proof(["L"], mul(ZERO, L), ZERO, "  ", tac="fun v => by qringc")
A, = VV(1)
AZ0 = eqv_proof(["A"], add(A, ZERO), A, "  ", tac="fun v => by qringc")
src = open(sys.argv[1]).read()
for k_, vv in dict(DST=DST, AZ0=AZ0, ZL=ZL).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
