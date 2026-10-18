import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
Fg, Fz, cv, dp = VV(4)
SPLITC = eqv_proof(["Fg", "Fz", "cv", "dp"], mul(mul(add(Fg, neg(Fz)), cv), dp),
                   add(mul(mul(Fg, cv), dp), neg(mul(Fz, mul(mul(one, cv), dp)))), "  ", TAC)
c, A, S = VV(3)
CSUB = eqv_proof(["c", "A", "S"], mul(c, add(A, neg(S))), add(mul(c, A), neg(mul(c, S))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(SPLITC=SPLITC, CSUB=CSUB).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
