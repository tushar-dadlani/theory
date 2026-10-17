import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from cxgen import *
one = ('c', "(.const 1)", "(.const 0)")
# P recurrence: w(z+h) − (y z) z − ((c+1)(y z)) h ≈ (z+h)(w − y z − (c y) h) + (c y)(h h)
w,y,z,h,c = [V(i) for i in range(5)]
lhs = sub(sub(mul(w, add(z,h)), mul(mul(y,z),z)), mul(mul(add(c,one), mul(y,z)), h))
rhs = add(mul(add(z,h), sub(sub(w, mul(y,z)), mul(mul(c,y),h))), mul(mul(c,y), mul(h,h)))
TAC = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; ring")
PREC = eqv_proof(["w","y","z","h","c"], lhs, rhs, "  ", TAC)
# D step: (S1h + a2 X) − (S1 + a2 Y) − ((S' + (c a2) Y') h) ≈ (S1h − S1 − S' h) + a2 (X − Y − (c Y') h)
s1h,s1,sp,a2,X,Y,Yp,hh,cc = [V(i) for i in range(9)]
lhs = sub(sub(add(s1h, mul(a2,X)), add(s1, mul(a2,Y))), mul(add(sp, mul(mul(cc,a2),Yp)), hh))
rhs = add(sub(sub(s1h,s1), mul(sp,hh)), mul(a2, sub(sub(X,Y), mul(mul(cc,Yp),hh))))
DSTEP = eqv_proof(["s1h","s1","sp","a2","X","Y","Yp","hh","cc"], lhs, rhs, "  ")
# D base: (a0 p0 + a1 X) − (a0 p0' + a1 Y) − (((c a1) p0'') h) ≈ a1 (X − Y − (c p0'') h) + a0 (p0 − p0')
a0,p0,a1,X1,Y1,q0,h1,c1 = [V(i) for i in range(8)]
lhs = sub(sub(add(mul(a0,p0), mul(a1,X1)), add(mul(a0,p0), mul(a1,Y1))), mul(mul(mul(c1,a1),q0), h1))
rhs = mul(a1, sub(sub(X1,Y1), mul(mul(c1,q0),h1)))
DBASE = eqv_proof(["a0","p0","a1","X","Y","q0","h","c"], lhs, rhs, "  ")
TAC1 = ("fun v => by\n      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,\n"
       "        mul_num, mul_den, ofInt, Int.natCast_mul, show (1 : Q).num = 1 from rfl,\n"
       "        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,\n"
       "        show (0 : Q).den = 1 from rfl]; push_cast; ring")
c1 = ('c', "(.const (ofInt ((1 : Nat) : Int)))", "(.const 0)")
zz, hz = V(0), V(1)
P0 = eqv_proof(["z","h"], sub(sub(mul(one, add(zz,hz)), mul(one, zz)), mul(mul(c1, one), hz)),
    ('c', "(.const 0)", "(.const 0)"), "  ", TAC1)
Fzh,Fz,Fp,S1h,S1,Sp,hq = [V(i) for i in range(7)]
lhs = sub(sub(Fzh, Fz), mul(Fp, hq))
rhs = sub(add(add(sub(sub(S1h,S1), mul(Sp,hq)), sub(Fzh,S1h)), neg(sub(Fz,S1))), mul(sub(Fp,Sp), hq))
SPLIT = eqv_proof(["Fzh","Fz","Fp","S1h","S1","Sp","h"], lhs, rhs, "  ")
src = open(sys.argv[1]).read()
for k,vv in dict(PREC=PREC, DSTEP=DSTEP, DBASE=DBASE, P0=P0, SPLIT=SPLIT).items():
    src = src.replace("@@"+k+"@@", vv)
open(sys.argv[2],'w').write(src)
