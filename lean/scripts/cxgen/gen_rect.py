import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; push_cast; ring")
cI = ('c', "(.const 0)", "(.const 1)")
hlf = ('c', "(.const (invSucc 1))", "(.const 0)")
def VV(n): return [V(i) for i in range(n)]
def sub4(B, Vv, T, L): return add(add(add(B, Vv), neg(T)), neg(L))
BL, Vc, TL, V1, BR, V2, TR = VV(7)
GLUEV = eqv_proof(["BL", "Vc", "TL", "V1", "BR", "V2", "TR"],
                  add(sub4(BL, Vc, TL, V1), sub4(BR, V2, TR, Vc)),
                  sub4(add(BL, BR), V2, add(TL, TR), V1), "  ")
B, VR1, Tc, VL1, VR2, T, VL2 = VV(7)
GLUEH = eqv_proof(["B", "VR1", "Tc", "VL1", "VR2", "T", "VL2"],
                  add(sub4(B, VR1, Tc, VL1), sub4(Tc, VR2, T, VL2)),
                  sub4(B, add(VR1, VR2), T, add(VL1, VL2)), "  ")
B1, V1_, T1, L1, B2, V2_, T2, L2 = VV(8)
ADD4 = eqv_proof(["B1", "V1", "T1", "L1", "B2", "V2", "T2", "L2"],
                 add(sub4(B1, V1_, T1, L1), sub4(B2, V2_, T2, L2)),
                 sub4(add(B1, B2), add(V1_, V2_), add(T1, T2), add(L1, L2)), "  ")
B1, V1_, T1, L1 = VV(4)
NEG4 = eqv_proof(["B", "V", "T", "L"], neg(sub4(B1, V1_, T1, L1)),
                 sub4(neg(B1), neg(V1_), neg(T1), neg(L1)), "  ")
P11, P21, P22, P12 = VV(4)
CORNER = eqv_proof(["P11", "P21", "P22", "P12"],
                   sub4(add(P21, neg(P11)), add(P22, neg(P21)), add(P22, neg(P12)), add(P12, neg(P11))),
                   ('zero',), "  ", TAC)
al, be, c0, z, H = VV(5)
def aff(w): return add(al, mul(be, add(w, neg(c0))))
def affP(w):
    u = add(w, neg(c0))
    return add(mul(al, u), mul(mul(be, mul(u, u)), hlf))
POLY = eqv_proof(["α", "β", "c0", "z", "H"],
                 add(add(affP(add(z, H)), neg(affP(z))), neg(mul(aff(z), H))),
                 mul(mul(be, mul(H, H)), hlf), "  ", TAC)
a, b = VV(2)
MULCI = eqv_proof(["a", "b"], add(mul(a, cI), neg(mul(b, cI))), mul(add(a, neg(b)), cI), "  ", TAC)
DISTR = eqv_proof(["a", "b"], mul(add(a, b), cI), add(mul(a, cI), mul(b, cI)), "  ", TAC)
NEGCI = eqv_proof(["a"], mul(neg(V(0)), cI), neg(mul(V(0), cI)), "  ", TAC)
al, be, c0, z, w = VV(5)
AFFSUB = eqv_proof(["α", "β", "c0", "z", "w"], add(aff(z), neg(aff(w))), mul(be, add(z, neg(w))), "  ")
src = open(sys.argv[1]).read()
for k_, vv in dict(GLUEV=GLUEV, GLUEH=GLUEH, ADD4=ADD4, NEG4=NEG4, CORNER=CORNER, POLY=POLY,
                   MULCI=MULCI, DISTR=DISTR, NEGCI=NEGCI, AFFSUB=AFFSUB).items():
    src = src.replace("@@" + k_ + "@@", vv)
open(sys.argv[2], 'w').write(src)
