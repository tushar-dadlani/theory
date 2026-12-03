"""Generate BSDp5E<p>a.lean / BSDp5E<p>b.lean for the Gen4 certificate."""
import sys, math
from fractions import Fraction as F
from cert import an
import gen4, gen3_files
names=gen3_files.names

def wrap_ints(xs, indent="  ", width=108):
    out=[]; cur=indent+"["
    for i,x in enumerate(xs):
        piece=f"{x}" + (", " if i<len(xs)-1 else "]")
        if len(cur)+len(piece)>width:
            out.append(cur.rstrip()); cur=indent+" "
        cur+=piece
    out.append(cur)
    return "\n".join(out)

def blocks_proof(name, prop, M, B):
    """theorems name_j : ∀ i, i < sz → prop (i + off); and name_all : ∀ m, m < M → prop m"""
    s=""; bl=[]; k=0; j=0
    while k<M:
        sz=min(B,M-k); bl.append((j,k,sz)); k+=sz; j+=1
    for j,k,sz in bl:
        arg="i" if k==0 else f"(i + {k})"
        s+=f"""set_option maxRecDepth 100000 in
theorem {name}{j} : ∀ i, i < {sz} → {prop(arg)} := by decide +kernel
"""
    s+=f"""
theorem {name}_all : ∀ m, m < {M} → {prop('m')} := fun m hm => by
"""
    for j,k,sz in bl:
        last = j==len(bl)-1
        if k==0:
            if last:
                s+=f"""  exact {name}0 m hm
"""
            else:
                s+=f"""  by_cases h{j} : m < {sz}
  · exact {name}0 m h{j}
"""
        elif not last:
            s+=f"""  by_cases h{j} : m < {k+sz}
  · have h := {name}{j} (m - {k}) (by omega); rwa [show m - {k} + {k} = m by omega] at h
"""
        else:
            s+=f"""  · have h := {name}{j} (m - {k}) (by omega); rwa [show m - {k} + {k} = m by omega] at h
"""
    return s

def gen_b(p,a,b,e0,k,N0,T,C,U,L,B=100):
    sub=names[p]; q=p-1; M=N0
    rr=f"(rr {a} {b})"
    en,ed=e0.numerator,e0.denominator
    Ui=wrap_ints(U); Li=wrap_ints(L)
    propU=lambda m: (f"Q.Le (lgQ U{p} ({m} + 1) + invSucc {m} * (pwQ {rr} ({m} + 1) + invSucc {k} * "
                     f"(Umg {q} {m} * pwQ {rr} ({m} + 1)))) (lgQ U{p} {m})")
    propL=lambda m: (f"Q.Le (lgQ L{p} {m}) (lgQ L{p} ({m} + 1) + invSucc ({m} + 1) * (pwQ e0{p} ({m} + 2) + "
                     f"-(invSucc {k} * (Umg {q} ({m} + 1) * pwQ {rr} ({m} + 2)))))")
    s=f"""/-
  TDLean.Millennium.BSDp5E{p}b -- **BSD rank 1 for `E{sub} : y² = x³ − {p*p}x`: `Re Λ{sub}′(1) ≥ {2*T}`**
  (choice-free `L'(E{sub}, 1) ≠ 0`).

  The near-exact generic certificate `BSDp5Gen4.LamPD_one_ge4` at `p = {p}` (`q = {q}`), head `n ≤ {N0+1}`:
  * `r = {a}/{a+b+1} ≥ e^{{−1.1106/{p}}}` (`hG{p}`), `e₀ = {float(e0):g} ≤ e^{{−λ₀}}` (`he0{p}`), `ε = 1/{k+1}`;
  * the tables `U{p}`, `L{p}` (`m ≤ {M}`, denominators `10¹²`) with `Tₘ(ε) ≤ Uₘ`, `Tₘ(−ε) ≥ Lₘ`
    (`BSDp5Gen4.Tabs`, {2*((M+B-1)//B)} `decide +kernel` blocks of local checks);
  * every term with `aₙ ≠ 0` (`tb{p}`, `BSDp5E{p}a`) bounded through `ιₘ T(±ε)`, the tail as in `BSDp5Gen1`:
    `Cc4 ≈ {C:.2f} ≥ {T}` (`Cc{p}_ge`, one `decide +kernel`), so **`LamPD{p}_one_ge`**: `Re Λ{sub}′(1) ≥ {2*T}`;
  * **`LamPD{p}_cert`**: the certificate `Re Λ{sub}′(1) ≥ 1/(0+1)` for `BridgeBSDp5Final.BSD_Ep5_of_point_deriv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen4
import TDLean.Millennium.BSDp5E{p}a

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- `n/10¹²`. -/
def qD{p} (n : Int) : Q := ⟨n, 1000000000000, by decide⟩

def e0{p} : Q := ⟨{en}, {ed}, by decide⟩

set_option maxRecDepth 100000 in
/-- `e^{{−1.1106/{p}}} ≤ {a}/{a+b+1}`. -/
theorem hG{p} : R.Le (Gkg {q} 1) (R.ofQ {rr}) :=
  Gkg_1_le {q} _ (K := 24) (by decide) (by decide +kernel) (rr_nonneg _ _)

set_option maxRecDepth 100000 in
/-- `{float(e0):g} ≤ e^{{−λ₀}}`. -/
theorem he0{p} : R.Le (R.ofQ e0{p}) (R.exp (-R.exp (LbP ({q} + 1) 0))) :=
  eps0g {q} (qbU * invSucc {q}) e0{p} (K := 24) (by decide) (Q.le_refl _) (by unfold e0{p}; decide +kernel)
    (by unfold e0{p}; decide)

/-- The upper table (numerators over `10¹²`). -/
def U{p}n : List Int :=
{Ui}

/-- The lower table (numerators over `10¹²`). -/
def L{p}n : List Int :=
{Li}

def U{p} : List Q := U{p}n.map qD{p}
def L{p} : List Q := L{p}n.map qD{p}

"""
    s+=blocks_proof(f"tU{p}_", propU, M, B)
    s+="\n"+blocks_proof(f"tL{p}_", propL, M, B)
    s+=f"""
set_option maxRecDepth 100000 in
theorem tabs{p} : Tabs {q} {rr} e0{p} {k} U{p} L{p} {M} where
  hU := tU{p}__all
  hUe := by decide +kernel
  hL := tL{p}__all
  hLe := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The rational check** `Cc4 ≥ {T}`. -/
theorem Cc{p}_ge : Q.Le (mq {T}) (Cc4 {q} {a} {b} U{p} L{p} tb{p} {N0}) := by decide +kernel

theorem cP{p}_one : cP {p} 1 = 1 := by rw [cP_eqG {p} (by decide)]; decide +kernel

theorem rootNP{p} : rootNP {p} = -1 := by decide +kernel

/-- **`Re Λ{sub}′(1) ≥ {2*T}`** for `y² = x³ − {p*p}x`. -/
theorem LamPD{p}_one_ge :
    R.Le (R.ofQ (mq {T} + mq {T})) (LamPD {p} (rootNP {p}) (cP {p}) (cP_bd (by decide)) oneB).re := by
  rw [rootNP{p}]
  exact LamPD_one_ge4 {q} (cP {p}) (cP_bd (by decide)) hG{p} he0{p} (by unfold e0{p}; decide) tabs{p} tb{p}
    cP{p}_one {N0} (Nat.le_refl _) (fun n h2 hn => hlow{p} n h2 (by omega)) (cP_bd (by decide)) (by decide)
    Cc{p}_ge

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
    return s

if __name__=="__main__":
    p=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3]); e0=F(sys.argv[4]); k=int(sys.argv[5])
    N0=int(sys.argv[6]); T=int(sys.argv[7]); Mb=int(sys.argv[8]); outdir=sys.argv[9]
    r=F(a,a+b+1)
    assert r > math.exp(-1.1106/p) and e0 < math.exp(-1.1108/p)
    assert 90033*p <= 100000*(N0+2)
    C,Lw,U,L,tb=gen4.Cc4(p,a,b,e0,k,N0,N0)
    print("Cc4",float(C)); assert C>=T
    I=(N0+1+3)//4
    sa=gen3_files.gen_a(p,tb,I,Mb).replace("`jₙ` is the shift of `BSDp5Gen3.hd3`","`jₙ` unused here")
    open(f"{outdir}/BSDp5E{p}a.lean","w").write(sa)
    open(f"{outdir}/BSDp5E{p}b.lean","w").write(gen_b(p,a,b,e0,k,N0,T,float(C),U,L))
    print("I",I,"rows",len(tb))
