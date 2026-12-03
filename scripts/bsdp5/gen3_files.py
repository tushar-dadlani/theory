"""Generate BSDp5E<p>a.lean / BSDp5E<p>b.lean for the Gen3 certificate."""
import sys, math, json
from fractions import Fraction as F
from cert import an
import gen3
names={53:"₅₃",61:"₆₁",101:"₁₀₁",109:"₁₀₉",149:"₁₄₉"}

def gen_a(p,tb,I,M,B=16):
    sub=names[p]
    assert 4*I < (M+1)**2
    rows=", ".join(f"({n}, {d}, {j})" for n,d,j in tb)
    # wrap
    out=[]; cur="  ["
    for i,(n,d,j) in enumerate(tb):
        piece=f"({n}, {d}, {j})" + (", " if i<len(tb)-1 else "]")
        if len(cur)+len(piece)>108:
            out.append(cur.rstrip()); cur="   "
        cur+=piece
    out.append(cur)
    body="\n".join(out)
    blocks=[]; k=0; bi=0
    while k<I:
        sz=min(B,I-k); blocks.append((bi,k,sz)); k+=sz; bi+=1
    nneg=sum(1 for _,d,_ in tb if d<0); npos=len(tb)-nneg
    s=f"""/-
  TDLean.Millennium.BSDp5E{p}a -- **BSD rank 1 for `E{sub} : y² = x³ − {p*p}x`: the signed coefficient table
  of `aₙ(E{sub}) = cP {p} n` for `n ≤ {4*I}`** (choice-free).

  `tb{p}`: rows `(n, aₙ, jₙ)` for the {len(tb)} `n ≤ {tb[-1][0]}` used by the certificate ({nneg} with `aₙ < 0`, {npos} with
  `aₙ > 0`; `jₙ` is the shift of `BSDp5Gen3.hd3`). {len(blocks)} `decide +kernel` blocks of checks `sgnL` at
  `n = 4i + 1, …, 4i + 4` (`i < {I}`), each value on the box `[−{M}, {M}]²` (`BSDp5Gen2.thetaCoeff_boxG`), give
  **`hlow{p}`**: `tbD tb{p} n ≤ cP {p} n` for `2 ≤ n ≤ {4*I}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- The rows `(n, aₙ, jₙ)` for `y² = x³ − {p*p}x`. -/
def tb{p} : List (Nat × Int × Nat) :=
{body}

"""
    for bi,k,sz in blocks:
        arg = "i" if k==0 else f"(i + {k})"
        s+=f"""set_option maxRecDepth 100000 in
theorem sgnL{bi}_{p} : ∀ i, i < {sz} → sgnL {p} (tbD tb{p}) {M} {arg} := by decide +kernel
"""
    s+=f"""
theorem sgnL_all{p} : ∀ i, i < {I} → sgnL {p} (tbD tb{p}) {M} i := fun i hi => by
"""
    for bi,k,sz in blocks:
        last = bi==len(blocks)-1
        if k==0:
            s+=f"""  by_cases h{bi} : i < {sz}
  · exact sgnL0_{p} i h{bi}
"""
        elif not last:
            s+=f"""  by_cases h{bi} : i < {k+sz}
  · have h := sgnL{bi}_{p} (i - {k}) (by omega); rwa [show i - {k} + {k} = i by omega] at h
"""
        else:
            s+=f"""  · have h := sgnL{bi}_{p} (i - {k}) (by omega); rwa [show i - {k} + {k} = i by omega] at h
"""
    s+=f"""
/-- **The signed table**: `tbD tb{p} n ≤ cP {p} n` for `2 ≤ n ≤ {4*I}`. -/
theorem hlow{p} : ∀ n, 2 ≤ n → n ≤ 4 * {I} → tbD tb{p} n ≤ cP {p} n := fun n h2 hn =>
  hlowG {p} (tbD tb{p}) {M} {I} (by decide) sgnL_all{p} n (by omega) hn

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.hlow{p}' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlow{p}
"""
    return s

def gen_b(p,a,b,N,A,eps,E2,T,val,F0v,tb):
    sub=names[p]; q=p-1
    nneg=sum(1 for _,d,_ in tb if d<0); npos=len(tb)-nneg
    fr=lambda x: (x.numerator,x.denominator)
    An,Ad=fr(A); en,ed=fr(eps); E2n,E2d=fr(E2)
    return f"""/-
  TDLean.Millennium.BSDp5E{p}b -- **BSD rank 1 for `E{sub} : y² = x³ − {p*p}x`: `Re Λ{sub}′(1) ≥ {2*T}`**
  (choice-free `L'(E{sub}, 1) ≠ 0`).

  The sharper generic certificate `BSDp5Gen3.LamPD_one_ge3` at `p = {p}` (`q = {q}`), head `n ≤ {N+1}`:
  * `r = {a}/{a+b+1} ≥ e^{{−1.1106/{p}}}` (`hG{p}`, `Kt = {float(F(a+b+1,b+1)):g}`);
  * first term with `A = {float(A):g}`, `e^{{{float(2*A):g}}} ≤ {float(E2):g}`, `e^{{−λ₀}} ≥ {float(eps):g}`: `F0 ≈ {F0v}`;
  * the head (the rows of `tb{p}`: {nneg} terms with `aₙ < 0` bounded above with the shift `jₙ`, {npos} terms with
    `aₙ > 0` bounded below; `hlow{p}`) and the tail give `Cc3 ≈ {val} ≥ {T}` (`Cc{p}_ge`, one `decide +kernel`), so
    `Re I'(1) ≥ {T}` and **`LamPD{p}_one_ge`**: `Re Λ{sub}′(1) ≥ {2*T}`;
  * **`LamPD{p}_cert`**: the certificate `Re Λ{sub}′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E{p}a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

def eps{p} : Q := ⟨{en}, {ed}, by decide⟩
def A{p} : Q := ⟨{An}, {Ad}, by decide⟩
def E2{p} : Q := ⟨{E2n}, {E2d}, by decide⟩

set_option maxRecDepth 100000 in
/-- `e^{{−1.1106/{p}}} ≤ {a}/{a+b+1}`. -/
theorem hG{p} : R.Le (Gkg {q} 1) (R.ofQ (rr {a} {b})) :=
  Gkg_1_le {q} _ (K := 24) (by decide) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `{float(eps):g} ≤ e^{{−λ₀}}`. -/
theorem heps{p} : R.Le (R.ofQ eps{p}) (R.exp (-R.exp (LbP ({q} + 1) 0))) :=
  eps0g {q} (qbU * invSucc {q}) eps{p} (K := 24) (by decide) (Q.le_refl _) (by unfold eps{p}; decide +kernel)
    (by unfold eps{p}; decide)

set_option maxRecDepth 100000 in
/-- `e^{{2·{float(A):g}}} ≤ {float(E2):g}`. -/
theorem hE2{p} : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A{p})) (R.ofQ E2{p}) :=
  e2Ag A{p} E2{p} (K := 30) (by decide) (by unfold A{p} E2{p}; decide +kernel)

/-- The first-term bound. -/
def F0{p} : Q := F0g {q} (rr {a} {b}) A{p} eps{p} E2{p}

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc3 ≥ {T}`. -/
theorem Cc{p}_ge : Q.Le (mq {T}) (Cc3 {q} {a} {b} tb{p} F0{p} {N}) := by
  unfold F0{p} A{p} eps{p} E2{p}; decide +kernel

theorem cP{p}_one : cP {p} 1 = 1 := by rw [cP_eqG {p} (by decide)]; decide +kernel

theorem rootNP{p} : rootNP {p} = -1 := by decide +kernel

/-- **`Re Λ{sub}′(1) ≥ {2*T}`** for `y² = x³ − {p*p}x`. -/
theorem LamPD{p}_one_ge :
    R.Le (R.ofQ (mq {T} + mq {T})) (LamPD {p} (rootNP {p}) (cP {p}) (cP_bd (by decide)) oneB).re := by
  rw [rootNP{p}]
  exact LamPD_one_ge3 {q} (cP {p}) (cP_bd (by decide)) hG{p} tb{p}
    (term0g {q} (cP {p}) (cP_bd (by decide)) cP{p}_one hG{p} (rr_nonneg _ _) (by unfold A{p}; decide) heps{p}
      (by unfold eps{p}; decide) hE2{p} (by unfold E2{p}; decide))
    {N} (fun n h2 hn => hlow{p} n h2 (by omega)) (cP_bd (by decide)) (by decide) Cc{p}_ge

/-- **The certificate `Re Λ{sub}′(1) ≥ 1/(0+1)`** (`k = 0`). -/
theorem LamPD{p}_cert :
    R.Le (R.ofQ (invSucc 0)) (LamPD {p} (rootNP {p}) (cP {p}) (cP_bd (by decide)) oneB).re :=
  R.le_trans (R.ofQ_le (by decide)) LamPD{p}_one_ge

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Cc{p}_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc{p}_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD{p}_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD{p}_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD{p}_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD{p}_cert
"""

if __name__=="__main__":
    p=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3]); N=int(sys.argv[4]); usepos=sys.argv[5]=='1'
    A=F(sys.argv[6]); eps=F(sys.argv[7]); E2=F(sys.argv[8]); T=int(sys.argv[9]); M=int(sys.argv[10]); outdir=sys.argv[11]
    r=F(a,a+b+1)
    assert r > math.exp(-1.1106/p) and eps< math.exp(-1.1108/p) and E2>math.exp(2*A)
    assert 90033*p <= 100000*(N+2)
    tb=gen3.choose(p,r,N,usepos)
    for n,d,j in tb: assert d<=an(p,n) and n%4==1
    F0=gen3.F0g(p,r,A,eps,E2)
    C=gen3.Cc3(p,a,b,tb,F0,N)
    print("Cc3",float(C)); assert C>=T
    I=(N+1+3)//4
    open(f"{outdir}/BSDp5E{p}a.lean","w").write(gen_a(p,tb,I,M))
    open(f"{outdir}/BSDp5E{p}b.lean","w").write(gen_b(p,a,b,N,A,eps,E2,T,f"{float(C):.2f}",f"{float(F0):.2f}",tb))
    print("I",I,"M",M,"rows",len(tb))
