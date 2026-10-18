import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
s_, L = VV(2)
NPOW2 = eqv_proof(["s", "L"], add(neg(mul(s_, L)), neg(mul(s_, L))), neg(mul(add(s_, s_), L)), "  ")
u, v, z = VV(3)
UNIQ = eqv_proof(["u", "v", "z"], add(u, neg(v)),
                 add(mul(u, add(one, neg(mul(z, v)))), mul(v, add(mul(z, u), neg(one)))), "  ", TAC)
src = open(sys.argv[1]).read()
for k_, vv in dict(NPOW2=NPOW2, UNIQ=UNIQ).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
