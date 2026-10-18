import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
ONE, ZERO = ('one',), ('zero',)
G, S, E, K = VV(4)
FGS = eqv_proof(["G", "S", "E", "K"], mul(mul(add(G, neg(S)), E), K),
                add(mul(mul(G, E), K), neg(mul(mul(S, E), K))), "  ")
z, w, q = VV(3)
NPD = eqv_proof(["z", "w", "q"], add(mul(add(z, neg(ONE)), q), neg(mul(add(w, neg(ONE)), q))),
                mul(add(z, neg(w)), q), "  ", tac="fun v => by qringc")
a, b, c = VV(3)
PERM = eqv_proof(["a", "b", "c"], add(add(a, neg(b)), c), add(add(c, a), neg(b)), "  ")
B_, = VV(1)
Z0 = eqv_proof(["B"], add(ZERO, B_), B_, "  ", tac="fun v => by qringc")
src = open(sys.argv[1]).read()
for k_, vv in dict(FGS=FGS, NPD=NPD, PERM=PERM, Z0=Z0).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
