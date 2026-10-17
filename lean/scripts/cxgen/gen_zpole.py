import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
A, B, s_, h = VV(4)
u = add(s_, neg(one)); u1 = add(add(s_, h), neg(one))
I1 = eqv_proof(["A", "B", "s", "h"], add(add(mul(B, mul(u, A)), neg(mul(A, mul(u1, B)))), neg(mul(neg(mul(A, A)), h))),
               mul(mul(A, h), add(A, neg(B))), "  ", TAC)
I2 = eqv_proof(["A", "B", "s", "h"], add(mul(A, mul(u1, B)), neg(mul(B, mul(u, A)))), mul(mul(A, B), h), "  ", TAC)
u_, I, E = VV(3)
RES = eqv_proof(["u", "I", "E"], add(mul(u_, add(I, E)), neg(one)), add(add(mul(u_, I), neg(one)), mul(u_, E)),
                "  ", TAC)
src = open(sys.argv[1]).read()
for k_, vv in dict(I1=I1, I2=I2, RES=RES).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
