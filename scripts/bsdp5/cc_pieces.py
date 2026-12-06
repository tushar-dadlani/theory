"""Rewrite BSDp5E<p>b.lean (after split_b.py) so that `Cc<p>_ge` is proved in pieces via BSDp5Gen5:
checkpoints X_i <= Lw4 ... N_i, each its own `decide +kernel`.
usage: cc_pieces.py p a b e0 k N0 T dir npieces"""
import sys, math
from fractions import Fraction as F
import gen4
p=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3]); e0=F(sys.argv[4]); k=int(sys.argv[5])
N0=int(sys.argv[6]); T=int(sys.argv[7]); d=sys.argv[8]; npc=int(sys.argv[9])
q=p-1; D=10**12
C,Lw,U,L,tb=gen4.Cc4(p,a,b,e0,k,N0,N0)
iq17=gen4.iq17; ilo17=gen4.ilo17
dd={n:dv for n,dv,_ in tb}
iLo=lambda m: p*ilo17/(m+1)
Umg=lambda m: iq17*p/(m+1)
# partial sums Lw4 N
part=[None]*(N0+1)
s=iLo(0)*F(L[0],D); part[0]=s
for m in range(1,N0+1):
    dv=dd.get(m+1,0)
    if dv<0: s+= -(-dv)*(Umg(m)*F(U[m],D))
    elif dv>0: s+= dv*(iLo(m)*F(L[m],D))
    part[m]=s
assert s==Lw
cps=[round(N0*(i+1)/npc) for i in range(npc)]; cps[-1]=N0
X=[]
for i,Nc in enumerate(cps):
    X.append(math.floor(part[Nc]*D)-(i+1)*1000)   # numerators over 10^12, slightly below
Kt=F(a+b+1,b+1); At=6*gen4.E117*2*p*iq17
fin=F(X[-1],D)-Kt*At*F(a,a+b+1)**(N0+2)
assert fin>=T, float(fin)
rr=f"(rr {a} {b})"
tbl=f"U{p} L{p} tb{p}"
s_=f"""/-- Checkpoints `Xᵢ ≤ Lw4 … Nᵢ` (`Nᵢ = {', '.join(map(str,cps))}`; numerators over `10¹²`), for
  `BSDp5Gen5.Lw4_ge_step`. -/
"""
for i,Nc in enumerate(cps):
    s_+=f"def X{i}_{p} : Q := ⟨{X[i]}, 1000000000000, by decide⟩\n"
s_+="\n"
s_+=f"""set_option maxRecDepth 100000 in
theorem lw0_{p} : Q.Le X0_{p} (Lw4 {q} {tbl} {cps[0]}) := by unfold X0_{p}; decide +kernel
"""
for i in range(1,len(cps)):
    kk=cps[i]-cps[i-1]
    s_+=f"""
set_option maxRecDepth 100000 in
theorem lwF{i}_{p} : Q.Le X{i}_{p} (LwF {q} {tbl} X{i-1}_{p} {cps[i-1]} {kk}) := by
  unfold X{i}_{p} X{i-1}_{p}; decide +kernel

theorem lw{i}_{p} : Q.Le X{i}_{p} (Lw4 {q} {tbl} {cps[i]}) :=
  Lw4_ge_step {q} (N := {cps[i-1]}) (k := {kk}) lw{i-1}_{p} lwF{i}_{p}
"""
last=len(cps)-1
s_+=f"""
set_option maxRecDepth 100000 in
/-- **The rational check** `Cc4 ≥ {T}` (`Cc4 ≈ {float(C):.2f}`, checked in {len(cps)} pieces). -/
theorem Cc{p}_ge : Q.Le (mq {T}) (Cc4 {q} {a} {b} {tbl} {N0}) :=
  Cc4_of_Lw {q} lw{last}_{p} (by unfold X{last}_{p}; decide +kernel)
"""
f=f"{d}/BSDp5E{p}b.lean"
src=open(f).read()
old_hdr="set_option maxRecDepth 100000 in\n/-- **The rational check** "
i0=src.index(old_hdr); i1=src.index(":= by decide +kernel\n",i0)+len(":= by decide +kernel\n")
assert f"theorem Cc{p}_ge" in src[i0:i1]
src=src[:i0]+s_+src[i1:]
src=src.replace(f"import TDLean.Millennium.BSDp5E{p}b0\n",f"import TDLean.Millennium.BSDp5Gen5\nimport TDLean.Millennium.BSDp5E{p}b0\n")
src=src.replace(f"(`Cc{p}_ge`, one `decide +kernel`)",f"(`Cc{p}_ge`, {len(cps)} checkpoints through `BSDp5Gen5`)")
open(f,"w").write(src)
print("checkpoints",cps,"final",float(fin))
