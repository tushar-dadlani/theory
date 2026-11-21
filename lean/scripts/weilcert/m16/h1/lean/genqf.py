# function-form certificate generator: CxMeshQ{m}.lean
import sys, math
from mpmath import mp
mp.dps=40
m=int(sys.argv[1]); wave=sys.argv[2]; val=float(sys.argv[3]); gen=(sys.argv[4]=='1'); imp=sys.argv[5]
k=m-2; S=f"(meshW {k})"; c=k+4
NL=math.floor(math.exp(c))+1; N=NL-1
D=10**15
def isprime(p): return p>1 and all(p%q for q in range(2,int(p**.5)+1))
def ppbase(n):
    p=next(q for q in range(2,n+1) if n%q==0)
    x=n
    while x%p==0: x//=p
    return p if x==1 else None
def br(n):
    v=mp.log(n); lo=int(mp.floor(v*D)); return f"(⟨{lo}, {D}, by decide⟩, ⟨{lo+1}, {D}, by decide⟩)"
cases=[]; 
for mm in range(NL):
    n=mm+1; p=ppbase(n) if n>1 else None
    if p is not None: cases.append(f"  | {mm} => .pp {p} {br(p)} {br(n)}")
GEN=r'''
/-! ## Certificates as functions of `m` (one kernel check per entry) -/

def prIf (S : Spec) (cert : Nat → PEnt) : Nat → Q × Q
  | 0 => (0, 0)
  | n + 1 => iva (prIf S cert n) (entI S (cert n))

theorem prf_spec (S : Spec) (cert : Nat → PEnt) : ∀ N, (∀ m, m < N → entOK S m (cert m) = true) →
    (∀ m, m < N → Eqv (gwPrimeT S.adm m) (ofR (pT1r S m))) ∧ InIv (sR S N) (prIf S cert N)
  | 0, _ => ⟨fun m hm => absurd hm (Nat.not_lt_zero m), const_in 0⟩
  | N + 1, h => by
    have ih := prf_spec S cert N (fun m hm => h m (Nat.lt_succ_of_lt hm))
    have he := pent_spec S N (cert N) (h N (Nat.lt_succ_self N))
    refine ⟨fun m hm => ?_, iva_spec ih.2 he.1⟩
    rcases Nat.lt_or_ge m N with h1 | h1
    · exact ih.1 m h1
    · have : m = N := Nat.le_antisymm (Nat.le_of_lt_succ hm) h1
      subst this; exact he.2

theorem ltS {P : Nat → Prop} {N : Nat} (h : ∀ m, m < N → P m) (hN : P N) : ∀ m, m < N + 1 → P m := fun m hm => by
  rcases Nat.lt_or_ge m N with h1 | h1
  · exact h m h1
  · have : m = N := Nat.le_antisymm (Nat.le_of_lt_succ hm) h1
    subst this; exact hN

theorem lt0 {P : Nat → Prop} : ∀ m, m < 0 → P m := fun m hm => absurd hm (Nat.not_lt_zero m)

/-- **`Re gWArith S.adm` in a certified interval** from a function-form prime certificate. -/
theorem gWArith_fun (S : Spec) (hp : SpecPos S.L) {B : Nat} (hB : Q.Le (spAbsq S.L) (mq B)) (mG : Nat)
    (hL : geOK S.L = true) (hC : geChOK S.L = true) (cert : Nat → PEnt) (N : Nat)
    (h : ∀ m, m < N + 1 → entOK S m (cert m) = true)
    {c : Q} (hk : knotB S.L c = true) (hc : R.Le (R.exp (R.ofQ c)) (R.ofQ (mq (N + 1)))) :
    InIv (gWArith S.adm).re (iva (geInfI S.L mG) (ivNegR (ivMulR (2, 2) (prIf S cert (N + 1))))) ∧
      R.Eqv (gWArith S.adm).im (R.ofQ 0) := by
  have hi := geInf_in S hp hB mG hL hC
  have hr := prf_spec S cert (N + 1) h
  have hz : ∀ m, N < m → Eqv (gwPrimeT S.adm m) (ofR (R.ofQ 0)) := fun m hm =>
    spPrimeT_zero S m (knot_of (R.le_trans (lnat_geQ hc) (R.lnat_le (Nat.le_of_lt hm))) S.L hk)
  have hl : Eqv (gwLam S.adm) (ofR (sR S (N + 1))) :=
    eqv_trans (gwLam_sum S.adm hz) (dsum_sR S N (fun m hm => hr.1 m (Nat.lt_succ_of_le hm)))
  have he := gWArith_list_eqv S.adm _ _ hi.2 (R.eqv_refl _) hl
  exact ⟨inIv_respects (R.eqv_symm he.1) (iva_spec hi.1 (iv_in_negR (ivMulR_spec (const_in _) hr.2))), he.2⟩
''' if gen else ""
ents="\n".join(f"theorem mQ{m}e{mm} : entOK {S} {mm} (mQ{m}c {mm}) = true := by decide +kernel" for mm in range(NL))
hall="lt0"
for mm in range(NL): hall=f"(ltS {hall} mQ{m}e{mm})"
LO=round((val-2e-8)*1e15); HI=round((val+2e-8)*1e15)
cs="\n".join(cases)
print(f"""/-
  TDLean.Constructive.CxMeshQ{m} -- **{wave}: the mesh entry `qM {m}` enclosed**
  (move 16, hypothesis H1; mesh 1, the weight `cos({m}z)·ĝ(z)`, frequencies {k}…{k+4}).
{"" if not gen else '''
  * generic: `Cx.prIf`, `Cx.prf_spec`, **`Cx.gWArith_fun`** (the list certificate of W1126 as a function of `m`, one
    kernel check per entry: a single check over 149 entries exceeds the 8 GB cap);'''}
  * `Cx.mQ{m}c`: the prime certificate (`n ≤ {NL}`; prime powers carry log brackets), one check per entry;
  * **`Cx.qM{m}_in`**: `qM {m} ∈ [mQ{m}L, mQ{m}U]` via `Cx.qM_mesh`, `Cx.gWArith_fun` (archimedean part by
    `Cx.geInf_in`). mpmath: `{val!r}`. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.{imp}

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx
{GEN}
def mQ{m}c : Nat → PEnt
{cs}
  | _ => .z

{ents}

theorem mQ{m}_all : ∀ m, m < {N} + 1 → entOK {S} m (mQ{m}c m) = true := {hall}

theorem mQ{m}_pos : SpecPos {S}.L := gePos_of _ (by decide +kernel)
theorem mQ{m}_B : Q.Le (spAbsq {S}.L) (mq 100) := by decide +kernel
theorem mQ{m}_ge : geOK {S}.L = true := by decide +kernel
theorem mQ{m}_ch : geChOK {S}.L = true := by decide +kernel
theorem mQ{m}_kn : knotB {S}.L (mq {c}) = true := by decide +kernel
theorem mQ{m}_exp : R.Le (R.exp (R.ofQ (mq {c}))) (R.ofQ (mq ({N} + 1))) :=
  R.le_trans (R.exp_ofQ_le (mq {c}) (K := 40) (by decide)) (R.ofQ_le (by decide +kernel))

abbrev mQ{m}I : Q × Q := iva (geInfI {S}.L 0) (ivNegR (ivMulR (2, 2) (prIf {S} mQ{m}c ({N} + 1))))

theorem mQ{m}_arith : InIv (gWArith {S}.adm).re mQ{m}I ∧ R.Eqv (gWArith {S}.adm).im (R.ofQ 0) :=
  gWArith_fun {S} mQ{m}_pos mQ{m}_B 0 mQ{m}_ge mQ{m}_ch mQ{m}c {N} mQ{m}_all mQ{m}_kn mQ{m}_exp

abbrev mQ{m}L : Q := ⟨{LO}, 1000000000000000, by decide⟩
abbrev mQ{m}U : Q := ⟨{HI}, 1000000000000000, by decide⟩

theorem mQ{m}_lo : Q.Le mQ{m}L mQ{m}I.1 := by decide +kernel
theorem mQ{m}_hi : Q.Le mQ{m}I.2 mQ{m}U := by decide +kernel

/-- **`qM {m} ∈ [mQ{m}L, mQ{m}U]`** (mpmath: `{val!r}`). -/
theorem qM{m}_in : R.Le (R.ofQ mQ{m}L) (qM {m}) ∧ R.Le (qM {m}) (R.ofQ mQ{m}U) :=
  ⟨R.le_trans (R.ofQ_le mQ{m}_lo) (R.le_trans mQ{m}_arith.1.1 (R.le_of_eqv (R.eqv_symm (qM_mesh {k})))),
   R.le_trans (R.le_of_eqv (qM_mesh {k})) (R.le_trans mQ{m}_arith.1.2 (R.ofQ_le mQ{m}_hi))⟩

end Cx

end TDLean.Constructive""")
