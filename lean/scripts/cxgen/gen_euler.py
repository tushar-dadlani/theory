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
s_, A, B = VV(3)
NEG2 = eqv_proof(["s", "A", "B"], add(neg(mul(s_, A)), neg(mul(s_, B))), neg(mul(s_, add(A, B))), "  ")
A, B, C, D = VV(4)
R4 = eqv_proof(["A", "B", "C", "D"], add(add(A, B), add(C, D)), add(add(A, C), add(B, D)), "  ")
E, e, f = VV(3)
ASSOC = eqv_proof(["E", "e", "f"], add(add(E, e), f), add(E, add(e, f)), "  ")
(x,) = VV(1)
ZADD = eqv_proof(["x"], add(zero, x), x, "  ", TAC)
ADDZ = eqv_proof(["x"], x, add(x, zero), "  ", TAC)
c, X, y = VV(3)
DIST = eqv_proof(["c", "X", "y"], mul(c, add(X, y)), add(mul(c, X), mul(c, y)), "  ")
Zp, Z, c, SG, SF, SFN = VV(6)
SIEVE = eqv_proof(["Zp", "Z", "c", "SG", "SF", "SFN"], add(Zp, neg(add(Z, neg(mul(c, Z))))),
                  add(add(add(neg(add(SG, neg(Zp))), add(SF, neg(Z))), neg(mul(c, add(SFN, neg(Z))))),
                      add(add(SG, mul(c, SFN)), neg(SF))), "  ")
E, c, Z = VV(3)
EULSTEP = eqv_proof(["E", "c", "Z"], mul(mul(E, add(one, neg(c))), Z), add(mul(E, Z), neg(mul(c, mul(E, Z)))),
                    "  ", TAC)
Z, S = VV(2)
RATE = eqv_proof(["Z", "SL", "SQ"], add(Z, neg(one)),
                 add(add(neg(add(V(1), neg(Z))), add(V(1), neg(V(2)))), add(V(2), neg(one))), "  ", TAC)
src = open(sys.argv[1]).read()
for k_, vv in dict(NEG2=NEG2, R4=R4, ASSOC=ASSOC, ZADD=ZADD, ADDZ=ADDZ, DIST=DIST, SIEVE=SIEVE,
                   EULSTEP=EULSTEP, RATE=RATE).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
