import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
zero = ('c', "(.const 0)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
ia, ib, a, b = VV(4)
IV = eqv_proof(["ia", "ib", "a", "b"], add(ia, neg(ib)),
               add(add(mul(mul(ia, ib), add(b, neg(a))), mul(ia, add(one, neg(mul(b, ib))))),
                   neg(mul(ib, add(one, neg(mul(a, ia)))))), "  ", TAC)
A, B, C, D = VV(4)
ADD2 = eqv_proof(["A", "B", "C", "D"], add(add(A, B), neg(add(C, D))), add(add(A, neg(C)), add(B, neg(D))), "  ")
A, C = VV(2)
NEG2 = eqv_proof(["A", "C"], add(neg(A), neg(neg(C))), neg(add(A, neg(C))), "  ")
c, x, h = VV(3)
LIN = eqv_proof(["c", "x", "h"], add(add(mul(c, add(x, h)), neg(mul(c, x))), neg(mul(c, h))), zero, "  ", TAC)
z, h = VV(2)
ID = eqv_proof(["z", "h"], add(add(add(z, h), neg(z)), neg(mul(one, h))), zero, "  ", TAC)
src = open(sys.argv[1]).read()
for k_, vv in dict(IV=IV, ADD2=ADD2, NEG2=NEG2, LIN=LIN, ID=ID).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
