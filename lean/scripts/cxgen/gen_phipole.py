import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
u, e, e1, w, v = VV(5)
X = neg(mul(add(e, mul(w, e1)), v))
N = add(neg(mul(u, u)), e1)
PD = eqv_proof(["u", "e", "e1", "w", "v"], add(add(X, u), neg(mul(neg(N), mul(w, v)))),
               add(mul(add(mul(w, u), neg(one)), add(mul(e, v), neg(mul(u, v)))),
                   neg(mul(u, add(mul(add(one, mul(w, e)), v), neg(one))))), "  ", TAC)
ZINV = eqv_proof(["u", "e", "w", "v"], mul(add(V(0), V(1)), mul(V(2), V(3))),
                 add(mul(add(mul(V(2), V(0)), neg(one)), V(3)), mul(add(one, mul(V(2), V(1))), V(3))), "  ", TAC)
A, B, C = VV(3)
SUM = eqv_proof(["A", "B", "C"], add(add(A, neg(B)), C), add(add(A, C), neg(B)), "  ")
P, Rr = VV(2)
ADDSUB2 = eqv_proof(["P", "R"], add(add(P, Rr), neg(Rr)), P, "  ")
x = V(0)
ONESPLIT = eqv_proof(["x"], one, add(add(one, x), neg(x)), "  ", TAC)
src = open(sys.argv[1]).read()
for k_, vv in dict(PD=PD, ZINV=ZINV, SUM=SUM, ADDSUB2=ADDSUB2, ONESPLIT=ONESPLIT).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
