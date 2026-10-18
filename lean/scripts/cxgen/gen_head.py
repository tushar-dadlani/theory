import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
ONE, ZERO = ('one',), ('zero',)
w, P0, Q, H = VV(4)
JLIN = eqv_proof(["w", "P0", "Q", "H"],
                 add(add(neg(mul(w, add(P0, mul(Q, H)))), neg(neg(mul(w, P0)))),
                     neg(mul(neg(mul(w, Q)), H))), ZERO, "  ", tac="fun v => by qringc")
z, h, c, a = VV(4)
AFFC = eqv_proof(["z", "h", "c", "a"],
                 add(add(neg(mul(add(add(z, h), c), a)), neg(neg(mul(add(z, c), a)))),
                     neg(mul(neg(mul(ONE, a)), h))), ZERO, "  ", tac="fun v => by qringc")
I, E, w, Lc = VV(4)
PDER = eqv_proof(["I", "E", "w", "Lc"], mul(neg(I), mul(E, neg(mul(w, Lc)))),
                 mul(mul(Lc, E), mul(w, I)), "  ")
I, E1, E0 = VV(3)
ENDS = eqv_proof(["I", "E1", "E0"], add(mul(neg(I), E1), neg(mul(neg(I), E0))),
                 mul(add(E0, neg(E1)), I), "  ")
w, = VV(1)
ZZ = eqv_proof(["w"], neg(mul(w, ZERO)), ZERO, "  ", tac="fun v => by qringc")
s_, A, B = VV(3)
LQ = eqv_proof(["s", "A", "B"], add(neg(mul(add(s_, ZERO), add(B, neg(A)))), neg(mul(s_, A))),
               neg(mul(s_, B)), "  ", tac="fun v => by qringc")
l, N1, E, I, M2, K = VV(6)
HD = eqv_proof(["l", "N1", "E", "I", "M2", "K"],
               add(mul(mul(l, N1), mul(add(ONE, neg(E)), I)), neg(mul(add(ONE, neg(M2)), K))),
               add(add(mul(add(add(ZERO, mul(l, N1)), neg(mul(l, mul(E, N1)))), I), mul(M2, K)),
                   neg(K)), "  ", tac="fun v => by qringc")
s_, = VV(1)
AZ = eqv_proof(["s"], add(s_, ZERO), s_, "  ", tac="fun v => by qringc")
src = open(sys.argv[1]).read()
for k_, vv in dict(JLIN=JLIN, AFFC=AFFC, PDER=PDER, ENDS=ENDS, ZZ=ZZ, LQ=LQ, HD=HD, AZ=AZ).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
