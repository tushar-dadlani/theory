import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
cv, b, u, a = VV(4)
GEO1 = eqv_proof(["cv", "b", "u", "a"], add(cv, neg(add(b, mul(mul(u, b), cv)))),
                 add(mul(cv, add(one, neg(mul(a, b)))), mul(b, add(mul(add(a, neg(u)), cv), neg(one)))), "  ", TAC)
S, P, b, q, cv = VV(5)
EXP = eqv_proof(["S", "P", "b", "q", "cv"], add(S, mul(P, add(b, mul(q, cv)))),
                add(add(S, mul(P, b)), mul(mul(P, q), cv)), "  ")
A, E, B, c, F = VV(5)
R5 = eqv_proof(["A", "E", "B", "c", "F"], mul(mul(A, E), mul(B, mul(c, F))),
               mul(c, mul(mul(A, B), mul(E, F))), "  ")
F, U, X, D = VV(4)
FUXD = eqv_proof(["F", "U", "X", "D"], mul(mul(F, mul(U, X)), D), mul(U, mul(mul(F, X), D)), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(GEO1=GEO1, EXP=EXP, R5=R5, FUXD=FUXD).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
