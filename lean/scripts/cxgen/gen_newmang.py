import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
P, s, u, v = V(0), V(1), V(2), V(3)
AGREE = eqv_proof(["P", "s", "u", "v"], add(mul(add(P, v), u), neg(v)),
                  add(mul(add(P, neg(one)), u),
                      add(mul(neg(u), add(mul(add(s, neg(one)), v), neg(one))),
                          mul(v, add(mul(s, u), neg(one))))), "  ", TAC)
A, B, v = V(0), V(1), V(2)
QR = eqv_proof(["A", "B", "v"], add(A, v), add(add(add(A, neg(B)), v), B), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(AGREE=AGREE, QR=QR).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
