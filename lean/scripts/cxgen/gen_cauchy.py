import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
def VV(n): return [V(i) for i in range(n)]
z, t, W1, W2 = VV(4)
SEGSUB = eqv_proof(["z", "t", "W1", "W2"], add(add(z, mul(t, W1)), neg(add(z, mul(t, W2)))), mul(t, add(W1, neg(W2))), "  ")
C1, C2, z = VV(3)
WSUB = eqv_proof(["C1", "C2", "z"], add(add(C1, neg(z)), neg(add(C2, neg(z)))), add(C1, neg(C2)), "  ")
z0, Rr = VV(2)
CSUB = eqv_proof(["z0", "R"], add(add(z0, Rr), neg(z0)), Rr, "  ")
z0, Rr, z = VV(3)
TRI1 = eqv_proof(["z0", "R", "z"], Rr, add(add(add(z0, Rr), neg(z)), add(z, neg(z0))), "  ")
WZ = eqv_proof(["z0", "R", "z"], add(add(z0, Rr), neg(z)), add(Rr, neg(add(z, neg(z0)))), "  ")
z, t, W, z0 = VV(4)
SEGZ = eqv_proof(["z", "t", "W", "z0"], add(add(z, mul(t, W)), neg(z0)), add(add(z, neg(z0)), mul(t, W)), "  ")
w, h, z0 = VV(3)
SH = eqv_proof(["w", "h", "z0"], add(add(w, h), neg(z0)), add(add(w, neg(z0)), h), "  ")
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
a, b, c, iv, dp, d, f, W = VV(8)
STEP = eqv_proof(["a", "b", "c", "iv", "dp", "d", "f", "W"],
  add(add(mul(mul(add(a, neg(c)), iv), dp), neg(mul(mul(add(b, neg(c)), iv), dp))), neg(mul(d, mul(f, dp)))),
  add(mul(mul(add(add(a, neg(b)), neg(mul(f, mul(d, W)))), iv), dp), mul(mul(mul(d, f), dp), add(mul(W, iv), neg(one)))),
  "  ", TAC)
z, t, w, h = VV(4)
SEGH = eqv_proof(["z", "t", "w", "h"], add(z, mul(t, add(add(w, h), neg(z)))),
                 add(add(z, mul(t, add(w, neg(z)))), mul(t, h)), "  ")
z, t, d, W = VV(4)
SEGD = eqv_proof(["z", "t", "d", "W"], add(z, mul(add(t, d), W)), add(add(z, mul(t, W)), mul(d, W)), "  ")
t, f, h = VV(3)
TFH = eqv_proof(["t", "f", "h"], mul(mul(t, f), h), mul(f, mul(t, h)), "  ")
w, z, z0 = VV(3)
WZ2 = eqv_proof(["w", "z", "z0"], add(w, neg(z)), add(add(w, neg(z0)), neg(add(z, neg(z0)))), "  ")
z, c = VV(2)
ZC = eqv_proof(["z", "c"], add(z, mul(one, add(c, neg(z)))), c, "  ", TAC)
E, d, B = VV(3)
EDB = eqv_proof(["E", "d", "B"], add(E, mul(d, B)), add(E, mul(d, B)), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(WZ2=WZ2, ZC=ZC, STEP=STEP, SEGH=SEGH, SEGD=SEGD, TFH=TFH, SH=SH, SEGSUB=SEGSUB, WSUB=WSUB, CSUB=CSUB, TRI1=TRI1, WZ=WZ, SEGZ=SEGZ).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
