import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
ONE, ZERO = ('one',), ('zero',)
A, K, F1, Fn = VV(4)
RS = eqv_proof(["A", "K", "F1", "Fn"],
               add(add(add(A, neg(K)), neg(add(F1, neg(K)))), neg(add(Fn, neg(F1)))),
               add(A, neg(Fn)), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(RS=RS).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
