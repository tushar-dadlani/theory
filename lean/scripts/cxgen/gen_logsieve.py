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
A, B, c, n = VV(4)
WB = eqv_proof(["A", "B", "c", "n"], mul(add(A, B), mul(c, n)),
               add(mul(c, mul(B, n)), mul(mul(A, c), n)), "  ")
c, d = VV(2)
WZ = eqv_proof(["c", "d"], zero, add(mul(c, zero), mul(d, zero)), "  ", TAC)
WZ0 = eqv_proof(["c", "d"], zero, add(zero, add(mul(c, zero), mul(d, zero))), "  ", TAC)
G, c, W, d, Z, Gb, w, z = VV(8)
WR = eqv_proof(["G", "c", "W", "d", "Z", "Gb", "w", "z"],
               add(add(G, add(mul(c, W), mul(d, Z))), add(Gb, add(mul(c, w), mul(d, z)))),
               add(add(G, Gb), add(mul(c, add(W, w)), mul(d, add(Z, z)))), "  ")
Lp, L, c, d, Z, SG, SF, SFN, SZN = VV(9)
LSIEVE = eqv_proof(["Lp", "L", "c", "d", "Z", "SG", "SF", "SFN", "SZN"],
                   add(Lp, neg(add(add(L, neg(mul(c, L))), neg(mul(d, Z))))),
                   add(add(add(add(neg(add(SG, neg(Lp))), add(SF, neg(L))), neg(mul(c, add(SFN, neg(L))))),
                           neg(mul(d, add(SZN, neg(Z))))),
                       add(add(SG, add(mul(c, SFN), mul(d, SZN))), neg(SF))), "  ")
E, L0, H, z, c, d = VV(6)
X = add(mul(E, L0), neg(mul(H, z)))
LSTEP = eqv_proof(["E", "L0", "H", "z", "c", "d"],
                  add(add(X, neg(mul(c, X))), neg(mul(d, mul(E, z)))),
                  add(mul(mul(E, add(one, neg(c))), L0), neg(mul(add(mul(H, add(one, neg(c))), mul(d, E)), z))),
                  "  ", TAC)
L0, z = VV(2)
LS0 = eqv_proof(["L0", "z"], L0, add(mul(one, L0), neg(mul(zero, z))), "  ", TAC)
L, SL, SQ = VV(3)
LRATE = eqv_proof(["L", "SL", "SQ"], L, add(add(neg(add(SL, neg(L))), add(SL, neg(SQ))), SQ), "  ")
Lw, zD, SW, SG = VV(4)
NEGL = eqv_proof(["Lw", "zD", "SW", "SG"], add(Lw, neg(neg(zD))),
                 add(add(neg(add(SW, neg(Lw))), neg(add(SG, neg(zD)))), add(SW, SG)), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(WB=WB, WZ=WZ, WZ0=WZ0, WR=WR, LSIEVE=LSIEVE, LSTEP=LSTEP, LS0=LS0, LRATE=LRATE,
                   NEGL=NEGL).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
