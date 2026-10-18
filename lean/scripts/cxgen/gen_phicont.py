import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
P, Q_ = VV(2)
ID1 = eqv_proof(["P", "W"], P, add(mul(add(P, Q_), one), neg(Q_)), "  ", TAC)
D, u = VV(2)
NEGMUL = eqv_proof(["D", "u"], mul(neg(D), u), neg(mul(D, u)), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(ID1=ID1, NEGMUL=NEGMUL).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
