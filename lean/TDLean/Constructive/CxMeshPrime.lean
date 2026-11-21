/-
  TDLean.Constructive.CxMeshPrime -- **W1126: a list certificate for the prime part of a spectral weight**
  (move 16, hypothesis H1; generic tool for the mesh entries).

  The instances W919/W925/W929 wrote one theorem per prime power. Here one Boolean check covers a whole range:
  * **`Cx.PEnt`**: per `m` (`n = m + 1`) either `z` (`Λ(n) = 0`, checked by `lamC`) or `pp p P U` (`n` a power of the
    prime `p`, `P ∋ log p`, `U ∋ log n`, sign checks of `log n ± λ_j`);
  * **`Cx.pent_spec`**: `entOK S m e = true` ⇒ `pT1r S m ∈ entI S e` and `gwPrimeT S.adm m = pT1r S m`;
  * **`Cx.prr_spec`**: for a list `es` (top entry first) with `prOKr S es = true`, every term below `es.length` is in
    real form and `Σ_{m < es.length} pT1r S m ∈ prIr S es`;
  * **`Cx.gwLam_list`**: with the knot test `knotB S.L c` and `e^c ≤ es.length + 1` (all terms beyond vanish),
    `gwLam S.adm = Σ_{m < es.length} pT1r S m`; **`Cx.gWArith_list`**: `Re gWArith S.adm` lies in
    `geInfI − 2·prIr` and `Im gWArith S.adm = 0` (archimedean part by `Cx.geInf_in`, W1012).

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeshSpec
import TDLean.Constructive.CxSpecGEnc

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `Λ(n)` by a Boolean test -/

def vmZB (d : Nat) : Bool := (List.range (d + 1)).all (fun p => lamC p d == 0)

def vmPB (d p : Nat) : Bool :=
  decide (p < d + 1) && (List.range (d + 1)).all (fun q => q == p || lamC q d == 0) && (lamC p d == 1)

theorem vmZ_of {d : Nat} (h : vmZB d = true) : R.Eqv (R.vonM d) (R.ofQ 0) := by
  refine vonMz d (fun p hp => ?_)
  have := List.all_eq_true.1 h p (List.mem_range.2 hp)
  exact beq_iff_eq.mp this

theorem vmP_of {d p : Nat} (h : vmPB d p = true) : R.Eqv (R.vonM d) (R.lg p) := by
  simp only [vmPB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, hall⟩, h1⟩ := h
  refine vonM_pp d p hp (fun q hq hne => ?_) (beq_iff_eq.mp h1)
  have := List.all_eq_true.1 hall q (List.mem_range.2 hq)
  simp only [Bool.or_eq_true] at this
  rcases this with h2 | h2
  · exact absurd (beq_iff_eq.mp h2) hne
  · exact beq_iff_eq.mp h2

/-! ## One entry -/

/-- A certificate entry for the prime term `m` (`n = m + 1`). -/
inductive PEnt where
  | z : PEnt
  | pp (p : Nat) (P U : Q × Q) : PEnt

def entOK (S : Spec) (m : Nat) : PEnt → Bool
  | .z => vmZB (m + 1)
  | .pp p P U => vmPB (m + 1) p && lnatOK (p - 1) P.1 P.2 && lnatOK m U.1 U.2 && negLoOK (invSucc 1 * U.2) &&
      negHiOK (invSucc 1 * U.1) && (mnegOK U && slGsOK S.L U)

def entI (S : Spec) : PEnt → Q × Q
  | .z => (0, 0)
  | .pp _ P U => pT1I S P U

/-- **One entry**: the prime term in its interval, and in real form. -/
theorem pent_spec (S : Spec) (m : Nat) : ∀ e : PEnt, entOK S m e = true →
    InIv (pT1r S m) (entI S e) ∧ Eqv (gwPrimeT S.adm m) (ofR (pT1r S m))
  | .z, h => ⟨pT_zero S m (vmZ_of h), gpS_zero S m (vmZ_of h)⟩
  | .pp p P U, h => by
    simp only [entOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hv, hP⟩, hU⟩, hq1⟩, hq2⟩, hs⟩ := h
    have hU' := lnat_in hU
    have hs' : (mnegOK U && slGsOK S.L U) = true := by simp only [Bool.and_eq_true]; exact hs
    exact ⟨pT_in S m (vm_in (vmP_of hv) (lnat_in hP)) hU' ⟨hq1, hq2⟩ hs', gp_sgn S m hU' hs'⟩

/-! ## A list of entries -/

/-- `Σ_{m < n} pT1r S m`. -/
def sR (S : Spec) : Nat → R
  | 0 => R.ofQ 0
  | n + 1 => sR S n + pT1r S n

/-- The check, top entry first: `e :: es` certifies the term `m = es.length`. -/
def prOKr (S : Spec) : List PEnt → Bool
  | [] => true
  | e :: es => entOK S es.length e && prOKr S es

def prIr (S : Spec) : List PEnt → Q × Q
  | [] => (0, 0)
  | e :: es => iva (prIr S es) (entI S e)

/-- **The list check**: real form of every term below the length, and the interval of the partial sum. -/
theorem prr_spec (S : Spec) : ∀ es : List PEnt, prOKr S es = true →
    (∀ m, m < es.length → Eqv (gwPrimeT S.adm m) (ofR (pT1r S m))) ∧ InIv (sR S es.length) (prIr S es)
  | [], _ => ⟨fun m hm => absurd hm (Nat.not_lt_zero m), const_in 0⟩
  | e :: es, h => by
    simp only [prOKr, Bool.and_eq_true] at h
    have ih := prr_spec S es h.2
    have he := pent_spec S es.length e h.1
    refine ⟨fun m hm => ?_, iva_spec ih.2 he.1⟩
    rcases Nat.lt_or_ge m es.length with h1 | h1
    · exact ih.1 m h1
    · have : m = es.length := Nat.le_antisymm (Nat.le_of_lt_succ hm) h1
      subst this; exact he.2

theorem dsum_sR (S : Spec) : ∀ M, (∀ m, m ≤ M → Eqv (gwPrimeT S.adm m) (ofR (pT1r S m))) →
    Eqv (dsum (gwPrimeT S.adm) M) (ofR (sR S (M + 1)))
  | 0, h => eqv_trans (h 0 (Nat.le_refl 0)) (ofR_respR (RE.eqv [pT1r S 0] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qrc))
  | M + 1, h => eqv_trans (add_respects (dsum_sR S M (fun m hm => h m (Nat.le_succ_of_le hm))) (h (M + 1) (Nat.le_refl _)))
      ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

/-! ## The terms beyond the last knot -/

def knotB (L : List (Q × Q)) (c : Q) : Bool := L.all (fun p => decide (Q.Le 0 p.1) && decide (Q.Le p.1 c))

theorem knot_of {u : R} {c : Q} (hc : R.Le (R.ofQ c) u) : ∀ L : List (Q × Q), knotB L c = true → KnotLe u L
  | [], _ => trivial
  | p :: L, h => by
    simp only [knotB, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, R.le_trans (R.ofQ_le h.1.2) hc, knot_of hc L h.2⟩

/-- **The prime part from a list certificate.** -/
theorem gwLam_list (S : Spec) (e : PEnt) (es : List PEnt) (h : prOKr S (e :: es) = true) {c : Q}
    (hk : knotB S.L c = true) (hc : R.Le (R.exp (R.ofQ c)) (R.ofQ (mq (es.length + 1)))) :
    Eqv (gwLam S.adm) (ofR (sR S (es.length + 1))) ∧ InIv (sR S (es.length + 1)) (prIr S (e :: es)) := by
  have hr := prr_spec S (e :: es) h
  have hz : ∀ m, es.length < m → Eqv (gwPrimeT S.adm m) (ofR (R.ofQ 0)) := fun m hm =>
    spPrimeT_zero S m (knot_of (R.le_trans (lnat_geQ hc) (R.lnat_le (Nat.le_of_lt hm))) S.L hk)
  exact ⟨eqv_trans (gwLam_sum S.adm hz) (dsum_sR S es.length (fun m hm => hr.1 m (Nat.lt_succ_of_le hm))), hr.2⟩

/-! ## The arithmetic side -/

/-- `Re gWArith = Re gwInf − 2·Σ pT1r`. -/
theorem gWArith_list_eqv (A : AdmW) (x s : R) (hI : R.Eqv (gwInf A).im (R.ofQ 0)) (hx : R.Eqv (gwInf A).re x)
    (hL : Eqv (gwLam A) (ofR s)) : Eqv (gWArith A) (ofR (x + -(R.ofQ 2 * s))) :=
  eqv_trans (gWArith_inf A) (eqv_trans (add_respects (show Eqv (gwInf A) (ofR x) from ⟨hx, hI⟩)
    (neg_respects (eqv_trans (mul_respects (eqv_refl _) hL) (ofR_mul_ofR _ _))))
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩)

/-- **`Re gWArith S.adm` in a certified interval, `Im = 0`**, for a spectral weight with nonnegative frequencies:
  archimedean part by `geInf_in`, prime part by the list certificate. -/
theorem gWArith_list (S : Spec) (hp : SpecPos S.L) {B : Nat} (hB : Q.Le (spAbsq S.L) (mq B)) (mG : Nat)
    (hL : geOK S.L = true) (hC : geChOK S.L = true) (e : PEnt) (es : List PEnt) (h : prOKr S (e :: es) = true)
    {c : Q} (hk : knotB S.L c = true) (hc : R.Le (R.exp (R.ofQ c)) (R.ofQ (mq (es.length + 1)))) :
    InIv (gWArith S.adm).re (iva (geInfI S.L mG) (ivNegR (ivMulR (2, 2) (prIr S (e :: es))))) ∧
      R.Eqv (gWArith S.adm).im (R.ofQ 0) := by
  have hi := geInf_in S hp hB mG hL hC
  have hl := gwLam_list S e es h hk hc
  have he := gWArith_list_eqv S.adm _ _ hi.2 (R.eqv_refl _) hl.1
  exact ⟨inIv_respects (R.eqv_symm he.1) (iva_spec hi.1 (iv_in_negR (ivMulR_spec (const_in _) hl.2))), he.2⟩

end Cx

end TDLean.Constructive
