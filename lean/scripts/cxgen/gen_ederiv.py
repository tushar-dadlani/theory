import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
P1, P0, D, k = VV(4)
LIPSPLIT = eqv_proof(["P1", "P0", "D", "k"], add(P1, neg(P0)),
                     add(add(add(P1, neg(P0)), neg(mul(D, k))), mul(D, k)), "  ")
Lr, s_, h = VV(3)
WSTEP = eqv_proof(["Lr", "s", "h"], mul(Lr, add(add(s_, h), neg(one))),
                  add(mul(Lr, add(s_, neg(one))), mul(Lr, h)), "  ", TAC)
X, P1, P0 = VV(3)
BDIFF = eqv_proof(["X", "P1", "P0"], add(add(one, neg(mul(X, P1))), neg(add(one, neg(mul(X, P0))))),
                  neg(mul(X, add(P1, neg(P0)))), "  ", TAC)
X, P1, P0, D, Lr, h = VV(6)
RBETA = eqv_proof(["X", "P1", "P0", "D", "Lr", "h"],
                  add(add(add(one, neg(mul(X, P1))), neg(add(one, neg(mul(X, P0))))),
                      neg(mul(neg(mul(X, mul(D, Lr))), h))),
                  neg(mul(X, add(add(P1, neg(P0)), neg(mul(D, mul(Lr, h)))))), "  ", TAC)
E1, E, b1, b, g, d, h = VV(7)
PROD = eqv_proof(["E1", "E", "b1", "b", "g", "d", "h"],
                 add(add(mul(E1, b1), neg(mul(E, b))), neg(mul(add(mul(g, b), mul(E, d)), h))),
                 add(mul(add(add(E1, neg(E)), neg(mul(g, h))), b1),
                     add(mul(E, add(add(b1, neg(b)), neg(mul(d, h)))), mul(mul(g, h), add(b1, neg(b))))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(LIPSPLIT=LIPSPLIT, WSTEP=WSTEP, BDIFF=BDIFF, RBETA=RBETA, PROD=PROD).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
