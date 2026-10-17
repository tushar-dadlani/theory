import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
def omz(z): return add(one, neg(z))
z, S, P = V(0), V(1), V(2)
GBASE = eqv_proof(["z"], mul(omz(z), mul(one, one)), add(one, neg(mul(one, z))), "  ", TAC)
GSTEP = eqv_proof(["z", "S", "P"], mul(omz(z), add(S, mul(one, mul(P, z)))),
                  add(mul(omz(z), S), add(mul(P, z), neg(mul(mul(P, z), z)))), "  ", TAC)
W, zz = V(0), V(1)
GALG = eqv_proof(["W", "z"], add(add(one, neg(W)), add(W, neg(mul(W, zz)))),
                 add(one, neg(mul(W, zz))), "  ", TAC)
L = V(1); S2 = V(2)
LIMSPLIT = eqv_proof(["z", "L", "S"], add(mul(omz(z), L), neg(one)),
                     add(mul(omz(z), neg(add(S2, neg(L)))), add(mul(omz(z), S2), neg(one))), "  ", TAC)
DROP1 = eqv_proof(["W"], add(add(one, neg(W)), neg(one)), neg(W), "  ", TAC)
src = open(sys.argv[1]).read()
for k, vv in dict(GBASE=GBASE, GSTEP=GSTEP, GALG=GALG, LIMSPLIT=LIMSPLIT, DROP1=DROP1).items():
    src = src.replace("@@" + k + "@@", vv)
open(sys.argv[2], 'w').write(src)
