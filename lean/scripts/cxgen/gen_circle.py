import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
E, X, c, H = VV(4)
EXPD = eqv_proof(["E", "X", "c", "H"], add(add(mul(E, X), neg(E)), neg(mul(mul(c, E), H))),
                 mul(E, add(X, neg(add(one, mul(c, H))))), "  ", TAC)
A1, A0, g, p, H, Dl = VV(6)
CH = eqv_proof(["A1", "A0", "g", "p", "H", "Dl"], add(add(A1, neg(A0)), neg(mul(mul(g, p), H))),
               add(add(add(A1, neg(A0)), neg(mul(g, Dl))), mul(g, add(Dl, neg(mul(p, H))))), "  ")
z0, r, E1, E0, c, H = VV(6)
PD = eqv_proof(["z0", "r", "E1", "E0", "c", "H"],
               add(add(add(z0, mul(r, E1)), neg(add(z0, mul(r, E0)))), neg(mul(mul(r, mul(c, E0)), H))),
               mul(r, add(add(E1, neg(E0)), neg(mul(mul(c, E0), H)))), "  ")
F1, F0, D1, D0 = VV(4)
UCI = eqv_proof(["F1", "F0", "D1", "D0"], add(mul(F1, D1), neg(mul(F0, D0))),
                add(mul(add(F1, neg(F0)), D1), mul(F0, add(D1, neg(D0)))), "  ")
z0, r, E1, E0 = VV(4)
PSUB = eqv_proof(["z0", "r", "E1", "E0"], add(add(z0, mul(r, E1)), neg(add(z0, mul(r, E0)))),
                 mul(r, add(E1, neg(E0))), "  ")
r, c, E1, E0 = VV(4)
DSUB = eqv_proof(["r", "c", "E1", "E0"], add(mul(r, mul(c, E1)), neg(mul(r, mul(c, E0)))),
                 mul(mul(r, c), add(E1, neg(E0))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(EXPD=EXPD, CH=CH, PD=PD, UCI=UCI, PSUB=PSUB, DSUB=DSUB).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
