import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
one = ('c', "(.const 1)", "(.const 0)")
a0, a1, w = V(0), V(1), V(2)
HB = eqv_proof(["a0", "a1", "w"], add(mul(a0, one), mul(a1, mul(one, w))),
               add(mul(a0, one), mul(w, mul(a1, one))), "  ", TAC)
A, w2, T, c, P = V(0), V(1), V(2), V(3), V(4)
HS = eqv_proof(["A", "w", "T", "c", "P"], add(add(A, mul(w2, T)), mul(c, mul(P, w2))),
               add(A, mul(w2, add(T, mul(c, P)))), "  ")
F, A_, A2, w3, G, T3 = V(0), V(1), V(2), V(3), V(4), V(5)
HL = eqv_proof(["F", "A", "A2", "w", "G", "T"], add(F, neg(add(A_, mul(w3, G)))),
               add(neg(add(add(A2, mul(w3, T3)), neg(F))), add(add(A2, neg(A_)), mul(w3, add(T3, neg(G))))), "  ")
HD = eqv_proof(["A", "X"], add(add(V(0), V(1)), neg(V(0))), V(1), "  ")
X, Ph = V(0), V(1)
BR = eqv_proof(["X", "P"], add(one, neg(mul(X, Ph))),
               add(add(one, neg(X)), neg(mul(X, add(Ph, neg(one))))), "  ", TAC)
def VV(n): return [V(i) for i in range(n)]
A, P, w = VV(3)
NEGSTEP = eqv_proof(["A", "P", "w"], mul(mul(A, P), neg(w)), mul(neg(A), mul(P, w)), "  ")
E, A, P = VV(3)
ASSOC3 = eqv_proof(["E", "A", "P"], mul(E, mul(A, P)), mul(mul(E, A), P), "  ")
a, p_ = VV(2)
NEGMUL = eqv_proof(["a", "p"], mul(neg(a), p_), neg(mul(a, p_)), "  ")
S_, t = VV(2)
NEGADD = eqv_proof(["S", "t"], add(neg(S_), neg(t)), neg(add(S_, t)), "  ")
F1, F, S1, S2 = VV(4)
NEGLIM = eqv_proof(["F'", "F", "S'", "S"], add(F1, neg(neg(F))),
                   add(add(neg(add(S1, neg(F1))), add(S1, S2)), neg(add(S2, neg(F)))), "  ")
w, P = VV(2)
PHID = eqv_proof(["w", "P"], add(one, neg(add(one, mul(w, neg(P))))), mul(w, P), "  ", TAC)
s_, A = VV(2)
EXPA = eqv_proof(["s", "A"], add(neg(mul(s_, A)), A), neg(mul(add(s_, neg(one)), A)), "  ", TAC)
u, A, B = VV(3)
EXPB = eqv_proof(["u", "A", "B"], add(neg(mul(u, A)), neg(mul(B, u))), neg(mul(u, add(A, B))), "  ")
N_, C, Lr, P = VV(4)
TERM1 = eqv_proof(["N", "C", "Lr", "P"], mul(N_, add(one, neg(mul(mul(C, Lr), P)))),
                  add(N_, neg(mul(mul(N_, C), mul(Lr, P)))), "  ", TAC)
Lr, u, P, I = VV(4)
LPHI = eqv_proof(["Lr", "u", "P", "I"], mul(mul(mul(Lr, u), P), I), mul(mul(Lr, P), mul(u, I)), "  ")
U, E, I = VV(3)
TERM2 = eqv_proof(["U", "E", "I"], mul(U, mul(add(one, neg(E)), I)), mul(add(U, neg(mul(U, E))), I),
                  "  ", TAC)
Z, O, Qn, I, t, Qn1 = VV(6)
SUMSTEP = eqv_proof(["Z", "O", "Qn", "I", "t", "Qn1"],
                    add(add(Z, neg(mul(add(O, neg(Qn)), I))), add(t, neg(mul(add(Qn, neg(Qn1)), I)))),
                    add(add(Z, t), neg(mul(add(O, neg(Qn1)), I))), "  ")
Ze, I, Et, Z, O, Qn = VV(6)
FINAL = eqv_proof(["Ze", "I", "Et", "Z", "O", "Qn"], add(Ze, neg(add(I, Et))),
                  add(neg(add(Z, neg(Ze))), add(add(add(Z, neg(mul(add(O, neg(Qn)), I))), neg(Et)),
                      add(mul(add(O, neg(one)), I), neg(mul(Qn, I))))), "  ", TAC)
src = open(sys.argv[1]).read()
for k, vv in dict(HB=HB, HS=HS, HL=HL, HD=HD, BR=BR, NEGSTEP=NEGSTEP, ASSOC3=ASSOC3,
        NEGMUL=NEGMUL, NEGADD=NEGADD, NEGLIM=NEGLIM, PHID=PHID, EXPA=EXPA, EXPB=EXPB,
        TERM1=TERM1, LPHI=LPHI, TERM2=TERM2, SUMSTEP=SUMSTEP, FINAL=FINAL).items():
    src = src.replace("@@" + k + "@@", vv)
open(sys.argv[2], 'w').write(src)
