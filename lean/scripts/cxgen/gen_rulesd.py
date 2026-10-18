import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
ia, ic, a, c, g, h = VV(6)
P = add(mul(a, ia), neg(one))
Qq = add(mul(c, ic), neg(one))
LHS = add(add(ia, neg(ic)), neg(mul(neg(mul(g, mul(ic, ic))), h)))
RHS0 = add(neg(mul(mul(ia, ic), add(add(a, neg(c)), neg(mul(g, h))))),
           mul(mul(g, mul(ic, mul(ic, ia))), mul(h, add(a, neg(c)))))
INV = eqv_proof(["ia", "ic", "a", "c", "g", "h"], LHS,
                add(add(RHS0, mul(add(ic, neg(mul(mul(g, mul(ic, ic)), h))), P)),
                    mul(add(mul(mul(g, mul(ic, ia)), h), neg(ia)), Qq)), "  ", TAC)
A1, A0, B1, B0, G1, G2, h = VV(7)
ADDR = eqv_proof(["A1", "A0", "B1", "B0", "G1", "G2", "h"],
                 add(add(add(A1, B1), neg(add(A0, B0))), neg(mul(add(G1, G2), h))),
                 add(add(add(A1, neg(A0)), neg(mul(G1, h))), add(add(B1, neg(B0)), neg(mul(G2, h)))), "  ")
A1, A0, G, h = VV(4)
NEGR = eqv_proof(["A1", "A0", "G", "h"], add(add(neg(A1), neg(neg(A0))), neg(mul(neg(G), h))),
                 neg(add(add(A1, neg(A0)), neg(mul(G, h)))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(INV=INV, ADDR=ADDR, NEGR=NEGR).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
