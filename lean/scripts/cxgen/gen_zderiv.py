import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
(w,) = VV(1)
S1 = eqv_proof(["w"], add(mul(one, one), mul(one, mul(one, w))), add(one, w), "  ", TAC)
Ew, S, w = VV(3)
EXPLIM = eqv_proof(["Ew", "S", "w"], add(Ew, neg(add(one, w))),
                   add(neg(add(S, neg(Ew))), add(S, neg(add(one, w)))), "  ", TAC)
E, W, A, h = VV(4)
TERMID = eqv_proof(["E", "W", "A", "h"], add(add(mul(E, W), neg(E)), neg(mul(neg(mul(A, E)), h))),
                   mul(E, add(W, neg(add(one, neg(mul(h, A)))))), "  ", TAC)
Z1, t1, Z0, t0, G, g, h = VV(7)
SUMID = eqv_proof(["Z1", "t1", "Z0", "t0", "G", "g", "h"],
                  add(add(add(Z1, t1), neg(add(Z0, t0))), neg(mul(add(G, g), h))),
                  add(add(add(Z1, neg(Z0)), neg(mul(G, h))), add(add(t1, neg(t0)), neg(mul(g, h)))), "  ")
s_, h, A = VV(3)
NEGDIST = eqv_proof(["s", "h", "A"], neg(mul(add(s_, h), A)), add(neg(mul(s_, A)), neg(mul(h, A))), "  ")
src = open(sys.argv[1]).read()
for k, vv in dict(S1=S1, EXPLIM=EXPLIM, TERMID=TERMID, SUMID=SUMID, NEGDIST=NEGDIST).items():
    src = src.replace("@@" + k + "@@", vv)
open(sys.argv[2], 'w').write(src)
