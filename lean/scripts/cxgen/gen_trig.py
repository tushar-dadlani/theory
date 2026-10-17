import sys
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [qhalf, qmhalf, add_num, add_den, neg_num,\n"
       "        neg_den, mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
I = ('c', "(.const 0)", "(.const 1)")
nI = neg(I)
one = ('c', "(.const 1)", "(.const 0)")
half = ('c', "(.const qhalf)", "(.const 0)")
mhI = ('c', "(.const 0)", "(.const qmhalf)")
a,c,g,h = [V(i) for i in range(4)]
NEG = eqv_proof(["a","c","g","h"], sub(sub(neg(a), neg(c)), mul(neg(g), h)),
    neg(sub(sub(a,c), mul(g,h))), "  ")
e1,e2 = V(0),V(1)
COSD = eqv_proof(["e1","e2"], mul(half, add(mul(e1, mul(I, one)), mul(e2, mul(nI, one)))),
    neg(mul(mhI, add(e1, neg(e2)))), "  ", TAC)
SIND = eqv_proof(["e1","e2"], mul(mhI, add(mul(e1, mul(I, one)), neg(mul(e2, mul(nI, one))))),
    mul(half, add(e1, e2)), "  ", TAC)
PYTH = eqv_proof(["e1","e2"], add(mul(mul(half, add(e1,e2)), mul(half, add(e1,e2))),
    mul(mul(mhI, add(e1, neg(e2))), mul(mhI, add(e1, neg(e2))))), mul(e1, e2), "  ", TAC)
w = V(0)
COSR = eqv_proof(["w"], mul(half, add(w, ('conj', w))), ('ofR', w, 0), "  ", TAC)
SINR = eqv_proof(["w"], mul(mhI, add(w, neg(('conj', w)))), ('ofR', w, 1), "  ", TAC)
src = open(sys.argv[1]).read()
for k,vv in dict(NEG=NEG, COSD=COSD, SIND=SIND, PYTH=PYTH, COSR=COSR, SINR=SINR).items():
    src = src.replace("@@"+k+"@@", vv)
open(sys.argv[2],'w').write(src)
