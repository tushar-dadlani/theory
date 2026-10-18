import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
w, s_ = VV(2)
ADDBACK = eqv_proof(["w", "s"], w, add(add(w, neg(s_)), s_), "  ")
sL, tL, uL, S, T, U = VV(6)
LIMADD = eqv_proof(["sL", "tL", "uL", "S", "T", "U"], add(sL, neg(add(tL, uL))),
                   add(add(add(neg(add(S, neg(sL))), add(T, neg(tL))), add(U, neg(uL))),
                       add(S, neg(add(T, U)))), "  ")
X, c, u = VV(3)
SPLIT = eqv_proof(["X", "c", "u"], mul(X, u),
                  add(add(X, mul(mul(X, c), u)), mul(X, add(mul(add(one, neg(c)), u), neg(one)))), "  ", TAC)
E, c, G, d, u = VV(5)
EGT = eqv_proof(["E", "c", "G", "d", "u"], mul(mul(E, add(one, neg(c))), add(G, mul(d, u))),
                add(mul(mul(E, G), add(one, neg(c))), mul(mul(d, E), mul(add(one, neg(c)), u))), "  ", TAC)
G, Z, D, Gf, E = VV(5)
Xx = add(neg(D), neg(mul(Gf, Z)))
LIM = eqv_proof(["G", "Z", "D", "Gf", "E"], add(mul(G, Z), neg(neg(D))),
                add(add(neg(mul(Z, add(mul(E, neg(D)), neg(mul(mul(E, Gf), Z))))),
                        mul(Xx, add(mul(E, Z), neg(one)))),
                    neg(mul(Z, add(Gf, neg(G))))), "  ", TAC)
src = open(sys.argv[1]).read()
for k_, vv in dict(ADDBACK=ADDBACK, LIMADD=LIMADD, SPLIT=SPLIT, EGT=EGT, LIM=LIM).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
