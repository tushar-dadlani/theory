# generate CxMeshQ{m}.lean: enclosure of qM m = Re gWArith (meshW (m-2)).adm
import sys, math
PRE2="""
/-! ## Dropping the zero frequency (`k = 0`) -/

/-- `meshL 0` without its zero frequency (`c₀` becomes `1`). -/
def mesh2W : Spec where
  L := [(mq 1, -mq 2), (mq 2, mq 3), (mq 3, -mq 2), (mq 4, invSucc 1)]
  m2 := CE.eqv [] (e1 := .add (.mul (.mul (.const (-mq 2)) (.const (mq 1))) (.const (mq 1)))
      (.add (.mul (.mul (.const (mq 3)) (.const (mq 2))) (.const (mq 2)))
      (.add (.mul (.mul (.const (-mq 2)) (.const (mq 3))) (.const (mq 3)))
      (.add (.mul (.mul (.const (invSucc 1)) (.const (mq 4))) (.const (mq 4))) (.const 0)))))
    (e2 := .const 0) (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)

theorem spP_zero_fr (c : Q) (z : Cx) : Eqv (spP (mq 0) c z) (ofR (R.ofQ 0)) := by
  show Eqv (spK (mq 0) c * _) _
  have h : Eqv (spK (mq 0) c) (ofR (R.ofQ 0)) :=
    CE.eqv [] (e1 := .mul (.const c) (.mul (.mul (.mul (.const (mq 0)) (.const (mq 0))) (.const (mq 0))) (.const (mq 0))))
      (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  exact eqv_trans (mul_respects h (eqv_refl _)) (CE.eqv [rsS4 (spFr (mq 0) * z + ofR (R.ofQ 0)) +
    rsS4 (-spFr (mq 0) * z + ofR (R.ofQ 0))] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering))

theorem spH_mesh2 (z : Cx) : Eqv (spH (meshL 0) z) (spH mesh2W.L z) :=
  eqv_trans (add_respects (spP_zero_fr _ z) (eqv_refl _))
    (CE.eqv [spH mesh2W.L z] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))

theorem qM_mesh2 : R.Eqv (qM 2) (gWArith mesh2W.adm).re :=
  R.eqv_trans (qM_mesh 0) (gWArith_congr (meshW 0).adm mesh2W.adm spH_mesh2).1
"""

from mpmath import mp
mp.dps=40
m=int(sys.argv[1]); wave=sys.argv[2]; k=m-2
val=float(sys.argv[3])
S="mesh2W" if m==2 else f"(meshW {k})"
c=k+4                                   # largest frequency
NL=math.floor(math.exp(c))+1            # es.length+1 >= e^c  -> total entries NL (m=0..NL-1)
D=10**15
def isprime(p): return p>1 and all(p%q for q in range(2,int(p**.5)+1))
def ppbase(n):
    for p in range(2,n+1):
        if isprime(p) and n%p==0:
            x=n
            while x%p==0: x//=p
            return p if x==1 else None
    return None
def br(n):
    v=mp.log(n); lo=int(mp.floor(v*D)); return f"(⟨{lo}, {D}, by decide⟩, ⟨{lo+1}, {D}, by decide⟩)"
ents=[]
for mm in range(NL):
    n=mm+1; p=ppbase(n) if n>1 else None
    ents.append(".z" if p is None else f".pp {p} {br(p)} {br(n)}")
ents=ents[::-1]
CHK=int(sys.argv[4]) if len(sys.argv)>4 else 0
if CHK==0:
    CH=f"""def mQ{m}E : List PEnt := [
  {body}]

theorem mQ{m}_ok : prOKr {S} mQ{m}E = true := by decide +kernel
"""
else:
    # entries bottom-up chunks; ents is top-first
    bot=ents[::-1]; chunks=[bot[i:i+CHK] for i in range(0,len(bot),CHK)]
    CH=""
    if m==3:
        CH+="""/-! ## Chunked list checks -/

/-- The check of a block of entries sitting above `off` entries (top entry first). -/
def prAt (S : Spec) (off : Nat) : List PEnt → Bool
  | [] => true
  | e :: es => entOK S (es.length + off) e && prAt S off es

theorem prOKr_app (S : Spec) (b : List PEnt) (hb : prOKr S b = true) : ∀ a : List PEnt, prAt S b.length a = true →
    prOKr S (a ++ b) = true
  | [], _ => hb
  | e :: es, h => by
    simp only [prAt, Bool.and_eq_true] at h
    show (entOK S (es ++ b).length e && prOKr S (es ++ b)) = true
    rw [List.length_append, h.1, prOKr_app S b hb es h.2]; rfl

"""
    off=0; prev=None
    for i,cc in enumerate(chunks):
        top=cc[::-1]
        bd=",\n  ".join(top)
        CH+=f"def mQ{m}C{i} : List PEnt := [\n  {bd}]\n\n"
        CH+=f"theorem mQ{m}C{i}_ok : prAt {S} {off} mQ{m}C{i} = true := by decide +kernel\n\n"
        off+=len(cc)
    expr="[]"; okp="rfl"
    for i in range(len(chunks)):
        expr=f"mQ{m}C{i} ++ {expr}" if i>0 else f"mQ{m}C0"
    # build list E = C_{n-1} ++ ... ++ C0
    E=" ++ ".join(f"mQ{m}C{i}" for i in reversed(range(len(chunks))))+" ++ []"
    CH+=f"def mQ{m}E : List PEnt := {E}\n\n"
    pf="(prOKr_app {S} [] rfl mQ{m}C0 mQ{m}C0_ok)".replace("{S}",S).replace("{m}",str(m))
    acc=f"(mQ{m}C0 ++ [])"
    for i in range(1,len(chunks)):
        pf=f"(prOKr_app {S} {acc} {pf} mQ{m}C{i} mQ{m}C{i}_ok)"
        acc=f"(mQ{m}C{i} ++ {acc})"
    CH+=f"theorem mQ{m}_ok : prOKr {S} mQ{m}E = true := {pf}\n"
name=f"CxMeshQ{m}"
body=",\n  ".join(ents)
LO=round((val-2e-8)*1e15); HI=round((val+2e-8)*1e15); VAL=repr(val); QME="qM_mesh2" if m==2 else f"(qM_mesh {k})"
LOW=f"""
abbrev mQ{m}I : Q × Q := iva (geInfI {S}.L 0) (ivNegR (ivMulR (2, 2) (prIr {S} mQ{m}E)))

theorem mQ{m}_arith : InIv (gWArith {S}.adm).re mQ{m}I ∧ R.Eqv (gWArith {S}.adm).im (R.ofQ 0) :=
  gWArith_list {S} mQ{m}_pos mQ{m}_B 0 mQ{m}_ge mQ{m}_ch _ _ mQ{m}_ok mQ{m}_kn mQ{m}_exp

abbrev mQ{m}L : Q := ⟨{LO}, 1000000000000000, by decide⟩
abbrev mQ{m}U : Q := ⟨{HI}, 1000000000000000, by decide⟩

theorem mQ{m}_lo : Q.Le mQ{m}L mQ{m}I.1 := by decide +kernel
theorem mQ{m}_hi : Q.Le mQ{m}I.2 mQ{m}U := by decide +kernel

/-- **`qM {m} ∈ [mQ{m}L, mQ{m}U]`** (mpmath: `{VAL}`). -/
theorem qM{m}_in : R.Le (R.ofQ mQ{m}L) (qM {m}) ∧ R.Le (qM {m}) (R.ofQ mQ{m}U) :=
  ⟨R.le_trans (R.ofQ_le mQ{m}_lo) (R.le_trans mQ{m}_arith.1.1 (R.le_of_eqv (R.eqv_symm {QME}))),
   R.le_trans (R.le_of_eqv {QME}) (R.le_trans mQ{m}_arith.1.2 (R.ofQ_le mQ{m}_hi))⟩

end Cx

end TDLean.Constructive
"""
PRE=PRE2 if m==2 else ""
print(f"""/-
  TDLean.Constructive.{name} -- **{wave}: the mesh entry `qM {m}` enclosed**
  (move 16, hypothesis H1; mesh 1, the weight `cos({m}z)·ĝ(z)`, frequencies {k}…{k+4}).

  * `Cx.mQ{m}E`: the prime certificate (`n ≤ {NL}`; only prime powers carry data), **`Cx.mQ{m}_ok`** (one kernel check);
  * **`Cx.qM{m}_in`**: `qM {m} ∈ [mQ{m}L, mQ{m}U]` via `Cx.qM_mesh`, `Cx.gWArith_list` (archimedean part by
    `Cx.geInf_in`). Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeshPrime

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

{PRE}{CH}
theorem mQ{m}_pos : SpecPos {S}.L := gePos_of _ (by decide +kernel)
theorem mQ{m}_B : Q.Le (spAbsq {S}.L) (mq 100) := by decide +kernel
theorem mQ{m}_ge : geOK {S}.L = true := by decide +kernel
theorem mQ{m}_ch : geChOK {S}.L = true := by decide +kernel
theorem mQ{m}_kn : knotB {S}.L (mq {c}) = true := by decide +kernel
theorem mQ{m}_exp : R.Le (R.exp (R.ofQ (mq {c}))) (R.ofQ (mq {NL})) :=
  R.le_trans (R.exp_ofQ_le (mq {c}) (K := 40) (by decide)) (R.ofQ_le (by decide +kernel))
"""+LOW)
