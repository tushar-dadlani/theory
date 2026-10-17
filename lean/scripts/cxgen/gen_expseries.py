import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
zero = ('c', "(.const 0)", "(.const 0)")
one = ('c', "(.const 1)", "(.const 0)")
mone = neg(one)
# line: ofR(x+h) c ≈ ofR x c + ofR h c, with ofR x as ('ofR', var, 0) for a complex var whose re is x
# we use real-embedding variables X = ⟨x, 0⟩ written as complex vars with zero im: handle via generic vars
x,hh,c = V(0),V(1),V(2)
LINE = eqv_proof(["X","H","c"], mul(add(x,hh),c), add(mul(x,c), mul(hh,c)), "  ")
# product derivative: fp e + f (e (m 1)) ≈ 0 when fp = f, m = −1
f,e = V(0),V(1)
PRODZ = eqv_proof(["f","e"], add(mul(f,e), mul(f, mul(e, mul(mone, one)))), zero, "  ", TAC)
cc = V(0)
ONEMUL = eqv_proof(["c"], mul(one, cc), cc, "  ", TAC)
ZEROMUL = eqv_proof(["c"], mul(zero, cc), zero, "  ", TAC)
X, Y, P = V(0), V(1), V(2)
MULONE = eqv_proof(["X"], mul(X, one), X, "  ", TAC)
MULZERO = eqv_proof(["X"], mul(X, zero), zero, "  ", TAC)
ADDZT = eqv_proof(["X","Y","P"], add(X, mul(Y, mul(P, zero))), X, "  ", TAC)
SUBBACK = eqv_proof(["s","w"], V(1), add(V(0), neg(add(V(0), neg(V(1))))), "  ")
ADDNEG = eqv_proof(["c"], add(V(0), mul(mone, V(0))), zero, "  ", TAC)
REARR = eqv_proof(["X","f","e"], mul(V(0), mul(V(1), V(2))), mul(V(1), mul(V(0), V(2))), "  ")
src = open(sys.argv[1]).read()
for k,vv in dict(LINE=LINE, PRODZ=PRODZ, ONEMUL=ONEMUL, ZEROMUL=ZEROMUL, MULONE=MULONE,
        MULZERO=MULZERO, ADDZT=ADDZT, SUBBACK=SUBBACK, ADDNEG=ADDNEG, REARR=REARR).items():
    src = src.replace("@@"+k+"@@", vv)
open(sys.argv[2],'w').write(src)
