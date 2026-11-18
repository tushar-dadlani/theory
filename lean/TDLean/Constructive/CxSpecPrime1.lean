/-
  TDLean.Constructive.CxSpecPrime1 -- **W919: the prime terms of the translate weight, enclosed**
  (move 10, family certificates).

  * Generic, for a spectral weight `S`: the real form **`Cx.pT1r S m`** of `gwPrimeT S.adm m`
    (`Λ(n)·n^{−1/2}·½·(c₀·slJr(log n) + Σ_j c_j(slJr(log n + λ_j) + slJr(log n − λ_j)))`, `slJr m = 2π·spCub(m⁻)`),
    `Cx.gp_sgn` (from interval sign checks), `Cx.gpS_zero` (`Λ(n) = 0`), `Cx.vonMz`, `Cx.vonM_pp`
    (`Λ(p^k) = log p` by a kernel decision on `lamC`), the interval evaluator `Cx.slGsI` with `Cx.mneg_in`,
    **`Cx.pT_in`**.
  * For `S₁` (W917): brackets `lnI2 m` of `log(m+1)`, `m ≤ 19` (width `10⁻¹⁵`), `e³ ≤ 21` (`Cx.e3_le21`), so
    `gwPrimeT S1.adm m = 0` for `m ≥ 20` (`Cx.gp_big`, the knots `1, 2, 3 ≤ log(m+1)`), and
    **`Cx.gwLam_S1`**: `gwLam S1.adm = Σ_{m ≤ 19} pT1r S1 m` with **`Cx.pr1_in`** (the interval `pr1I`).
    mpmath: `Σ = 2.252856393738922`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecG1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-! ## The real form of a prime term -/

/-- `2π·spCub(m⁻)` (so `slJ m = ofR (slJr m)`). -/
abbrev slJr (m : R) : R := R.ofQ (mq 2) * R.pi * (-(mneg m * mneg m * mneg m) * R.ofQ (invSucc 5))

/-- `Σ_j c_j (slJr(u + λ_j) + slJr(u − λ_j))`. -/
def slGsR : List (Q × Q) → R → R
  | [], _ => R.ofQ 0
  | p :: L, u => R.ofQ p.2 * (slJr (u + R.ofQ p.1) + slJr (u + R.ofQ (-p.1))) + slGsR L u

theorem slGs_R (u : R) : ∀ L : List (Q × Q), Eqv (slGs L u) (ofR (slGsR L u))
  | [] => eqv_refl _
  | _ :: L => rq_add (iq_rr (rq_refl _) (rq_add (rq_refl _) (rq_refl _))) (slGs_R u L)

/-- **The prime term, real form.** -/
abbrev pT1r (S : Spec) (m : Nat) : R :=
  R.vonM (m + 1) * (R.exp (-(R.lnat m * R.ofQ (invSucc 1))) * (R.ofQ (invSucc 1) *
    (R.ofQ (-(spM0q S.L * mq 2)) * slJr (R.lnat m) + slGsR S.L (R.lnat m))))

theorem spPrimeT_real (S : Spec) (m : Nat) (s0 : Sgn (R.lnat m)) (sL : SgnL (R.lnat m) S.L) :
    Eqv (gwPrimeT S.adm m) (ofR (pT1r S m)) :=
  eqv_trans (spPrimeT S m s0 sL) (iq_rr (rq_refl _) (iq_rr (rq_refl _) (iq_rr (rq_refl _)
    (rq_add (iq_rr (sp_c0 S) (rq_refl _)) (slGs_R _ S.L)))))

theorem gpS_zero_alg (v : Cx) (hv : Eqv v (ofR (R.ofQ 0))) (X : Cx) : Eqv (v * X) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects hv (eqv_refl _)) (CE.eqv [X] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering))

theorem pT_zero_eq (S : Spec) (m : Nat) (hv : R.Eqv (R.vonM (m + 1)) (R.ofQ 0)) : R.Eqv (pT1r S m) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects hv (R.eqv_refl _)) (RE.eqv [R.exp (-(R.lnat m * R.ofQ (invSucc 1))) * (R.ofQ (invSucc 1) *
    (R.ofQ (-(spM0q S.L * mq 2)) * slJr (R.lnat m) + slGsR S.L (R.lnat m)))] (e1 := .mul (.const 0) (.var 0))
    (e2 := .const 0) fun v => by qrc)

/-- **A prime term with `Λ(n) = 0` vanishes** (no sign information needed). -/
theorem gpS_zero (S : Spec) (m : Nat) (hv : R.Eqv (R.vonM (m + 1)) (R.ofQ 0)) : Eqv (gwPrimeT S.adm m) (ofR (pT1r S m)) :=
  eqv_trans (eqv_trans (gwPrimeT_line S.adm m (spl_loc S (lnat_absB m)).2 (spl_dec S (lnat_absB m)).2)
    (gpS_zero_alg _ (ofR_respR hv) _)) (ofR_respR (R.eqv_symm (pT_zero_eq S m hv)))

theorem pT_zero (S : Spec) (m : Nat) (hv : R.Eqv (R.vonM (m + 1)) (R.ofQ 0)) : InIv (pT1r S m) (0, 0) :=
  ⟨R.le_of_eqv (R.eqv_symm (pT_zero_eq S m hv)), R.le_of_eqv (pT_zero_eq S m hv)⟩

/-! ## `Λ` by kernel decisions -/

theorem vonMz (d : Nat) (h : ∀ p, p < d + 1 → lamC p d = 0) : R.Eqv (R.vonM d) (R.ofQ 0) := by
  unfold R.vonM
  refine R.eqv_trans (R.fsum_single (q := 0) (d + 1) (Nat.succ_pos _) (fun i hi _ => ?_)) ?_
  · show R.Eqv (R.ofQ (mq (lamC i d)) * R.lg i) _
    rw [h i hi]; exact R.mq_zero_mul _
  · show R.Eqv (R.ofQ (mq (lamC 0 d)) * R.lg 0) _
    rw [h 0 (Nat.succ_pos _)]; exact R.mq_zero_mul _

theorem vonM_pp (d p : Nat) (hp : p < d + 1) (h : ∀ q, q < d + 1 → q ≠ p → lamC q d = 0) (h1 : lamC p d = 1) :
    R.Eqv (R.vonM d) (R.lg p) := by
  unfold R.vonM
  refine R.eqv_trans (R.fsum_single (q := p) (d + 1) hp (fun i hi hne => ?_)) ?_
  · show R.Eqv (R.ofQ (mq (lamC i d)) * R.lg i) _
    rw [h i hi hne]; exact R.mq_zero_mul _
  · show R.Eqv (R.ofQ (mq (lamC p d)) * R.lg p) _
    rw [h1]; exact R.mq_one_mul _

theorem vm_in {v L : R} {I : Q × Q} (hv : R.Eqv v L) (h : InIv L I) : InIv v I :=
  ⟨R.le_trans h.1 (R.le_of_eqv (R.eqv_symm hv)), R.le_trans (R.le_of_eqv hv) h.2⟩

/-! ## Interval evaluation -/

/-- A known sign of an interval. -/
def mnegOK (X : Q × Q) : Bool := decide (Q.Le 0 X.1) || decide (Q.Le X.2 0)

/-- The interval of `x⁻ = min(x, 0)`. -/
def mnegI (X : Q × Q) : Q × Q := bif decide (Q.Le 0 X.1) then (0, 0) else X

theorem mneg_in {x : R} {X : Q × Q} (h : InIv x X) (hc : mnegOK X = true) : InIv (mneg x) (mnegI X) := by
  unfold mnegOK at hc
  cases h1 : decide (Q.Le 0 X.1) with
  | true =>
    have h0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (of_decide_eq_true h1)) h.1
    have e := mneg_pos h0
    simp only [mnegI, h1, cond_true]
    exact ⟨R.le_of_eqv (R.eqv_symm e), R.le_of_eqv e⟩
  | false =>
    rw [h1, Bool.false_or] at hc
    have h0 : R.Le x (R.ofQ 0) := R.le_trans h.2 (R.ofQ_le (of_decide_eq_true hc))
    have e := mneg_neg h0
    simp only [mnegI, h1, cond_false]
    exact ⟨R.le_trans h.1 (R.le_of_eqv (R.eqv_symm e)), R.le_trans (R.le_of_eqv e) h.2⟩

theorem sgn_of {x : R} {X : Q × Q} (h : InIv x X) (hc : mnegOK X = true) : Sgn x := by
  unfold mnegOK at hc
  cases h1 : decide (Q.Le 0 X.1) with
  | true => exact Or.inl (R.le_trans (R.ofQ_le (of_decide_eq_true h1)) h.1)
  | false =>
    rw [h1, Bool.false_or] at hc
    exact Or.inr (R.le_trans h.2 (R.ofQ_le (of_decide_eq_true hc)))

abbrev slJrI (X : Q × Q) : Q × Q := ivMulR (ivMulR (mq 2, mq 2) (piL, piU)) (spI (mnegI X))

theorem slJr_in {x : R} {X : Q × Q} (h : InIv x X) (hc : mnegOK X = true) : InIv (slJr x) (slJrI X) :=
  ivMulR_spec (ivMulR_spec (const_in _) pi_in) (spc_in (mneg_in h hc))

def slGsI : List (Q × Q) → Q × Q → Q × Q
  | [], _ => (0, 0)
  | p :: L, U => iva (ivMulR (p.2, p.2) (iva (slJrI (ivAdd U (p.1, p.1))) (slJrI (ivAdd U (-p.1, -p.1))))) (slGsI L U)

def slGsOK : List (Q × Q) → Q × Q → Bool
  | [], _ => true
  | p :: L, U => mnegOK (ivAdd U (p.1, p.1)) && mnegOK (ivAdd U (-p.1, -p.1)) && slGsOK L U

theorem slGs_in {u : R} {U : Q × Q} (hu : InIv u U) : ∀ L : List (Q × Q), slGsOK L U = true → InIv (slGsR L u) (slGsI L U)
  | [], _ => const_in 0
  | p :: L, h => by
    simp only [slGsOK, Bool.and_eq_true] at h
    exact iva_spec (ivMulR_spec (const_in _) (iva_spec (slJr_in (shift_in hu p.1) h.1.1) (slJr_in (shift_in hu (-p.1)) h.1.2)))
      (slGs_in hu L h.2)

theorem sgnL_of {u : R} {U : Q × Q} (hu : InIv u U) : ∀ L : List (Q × Q), slGsOK L U = true → SgnL u L
  | [], _ => trivial
  | p :: L, h => by
    simp only [slGsOK, Bool.and_eq_true] at h
    exact ⟨sgn_of (shift_in hu p.1) h.1.1, sgn_of (shift_in hu (-p.1)) h.1.2, sgnL_of hu L h.2⟩

/-- **A prime term with known signs.** -/
theorem gp_sgn (S : Spec) (m : Nat) {U : Q × Q} (hU : InIv (R.lnat m) U) (hs : (mnegOK U && slGsOK S.L U) = true) :
    Eqv (gwPrimeT S.adm m) (ofR (pT1r S m)) := by
  simp only [Bool.and_eq_true] at hs
  exact spPrimeT_real S m (sgn_of hU hs.1) (sgnL_of hU S.L hs.2)

/-- The interval of a prime term. -/
abbrev pT1I (S : Spec) (lam U : Q × Q) : Q × Q :=
  ivMulR lam (ivMulR (negLo (invSucc 1 * U.2), negHi (invSucc 1 * U.1))
    (ivMulR (invSucc 1, invSucc 1) (iva (ivMulR (-(spM0q S.L * mq 2), -(spM0q S.L * mq 2)) (slJrI U)) (slGsI S.L U))))

/-- **The interval of a prime term.** -/
theorem pT_in (S : Spec) (m : Nat) {lam U : Q × Q} (hl : InIv (R.vonM (m + 1)) lam) (hU : InIv (R.lnat m) U)
    (hq : negLoOK (invSucc 1 * U.2) = true ∧ negHiOK (invSucc 1 * U.1) = true) (hs : (mnegOK U && slGsOK S.L U) = true) :
    InIv (pT1r S m) (pT1I S lam U) := by
  simp only [Bool.and_eq_true] at hs
  exact ivMulR_spec hl (ivMulR_spec (isq_in hU hq.1 hq.2) (ivMulR_spec (const_in _) (iva_spec (ivMulR_spec (const_in _)
    (slJr_in hU hs.1)) (slGs_in hU S.L hs.2))))

/-! ## The instance `S₁` -/

/-- The brackets of `log n`, `n = m + 1 ≤ 20`. -/
def lnI2 : Nat → Q × Q
  | 1 => (⟨693147180559945, wcS, by decide⟩, ⟨693147180559946, wcS, by decide⟩)
  | 2 => (⟨1098612288668109, wcS, by decide⟩, ⟨1098612288668110, wcS, by decide⟩)
  | 3 => (⟨1386294361119890, wcS, by decide⟩, ⟨1386294361119891, wcS, by decide⟩)
  | 4 => (⟨1609437912434100, wcS, by decide⟩, ⟨1609437912434101, wcS, by decide⟩)
  | 5 => (⟨1791759469228055, wcS, by decide⟩, ⟨1791759469228056, wcS, by decide⟩)
  | 6 => (⟨1945910149055313, wcS, by decide⟩, ⟨1945910149055314, wcS, by decide⟩)
  | 7 => (⟨2079441541679835, wcS, by decide⟩, ⟨2079441541679836, wcS, by decide⟩)
  | 8 => (⟨2197224577336219, wcS, by decide⟩, ⟨2197224577336220, wcS, by decide⟩)
  | 9 => (⟨2302585092994045, wcS, by decide⟩, ⟨2302585092994046, wcS, by decide⟩)
  | 10 => (⟨2397895272798370, wcS, by decide⟩, ⟨2397895272798371, wcS, by decide⟩)
  | 11 => (⟨2484906649788000, wcS, by decide⟩, ⟨2484906649788001, wcS, by decide⟩)
  | 12 => (⟨2564949357461536, wcS, by decide⟩, ⟨2564949357461537, wcS, by decide⟩)
  | 13 => (⟨2639057329615258, wcS, by decide⟩, ⟨2639057329615259, wcS, by decide⟩)
  | 14 => (⟨2708050201102210, wcS, by decide⟩, ⟨2708050201102211, wcS, by decide⟩)
  | 15 => (⟨2772588722239781, wcS, by decide⟩, ⟨2772588722239782, wcS, by decide⟩)
  | 16 => (⟨2833213344056216, wcS, by decide⟩, ⟨2833213344056217, wcS, by decide⟩)
  | 17 => (⟨2890371757896164, wcS, by decide⟩, ⟨2890371757896165, wcS, by decide⟩)
  | 18 => (⟨2944438979166440, wcS, by decide⟩, ⟨2944438979166441, wcS, by decide⟩)
  | 19 => (⟨2995732273553990, wcS, by decide⟩, ⟨2995732273553991, wcS, by decide⟩)
  | _ => (0, 0)

theorem vm0 : R.Eqv (R.vonM 1) (R.ofQ 0) :=
  vonMz 1 (by decide +kernel)

theorem pt0_in : InIv (pT1r S1 0) (0, 0) := pT_zero S1 0 vm0

theorem gp0 : Eqv (gwPrimeT S1.adm 0) (ofR (pT1r S1 0)) := gpS_zero S1 0 vm0

theorem vm1 : R.Eqv (R.vonM 2) (R.lnat 1) :=
  vonM_pp 2 2 (by decide) (by decide +kernel) (by decide)

theorem ln1c : lnatOK 1 (lnI2 1).1 (lnI2 1).2 = true := by decide +kernel

theorem iq1c : negLoOK (invSucc 1 * (lnI2 1).2) = true ∧ negHiOK (invSucc 1 * (lnI2 1).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg1c : (mnegOK (lnI2 1) && slGsOK S1.L (lnI2 1)) = true := by decide +kernel

theorem pt1_in : InIv (pT1r S1 1) (pT1I S1 (lnI2 1) (lnI2 1)) :=
  pT_in S1 1 (vm_in vm1 (lnat_in ln1c)) (lnat_in ln1c) iq1c sg1c

theorem gp1 : Eqv (gwPrimeT S1.adm 1) (ofR (pT1r S1 1)) := gp_sgn S1 1 (lnat_in ln1c) sg1c

theorem vm2 : R.Eqv (R.vonM 3) (R.lnat 2) :=
  vonM_pp 3 3 (by decide) (by decide +kernel) (by decide)

theorem ln2c : lnatOK 2 (lnI2 2).1 (lnI2 2).2 = true := by decide +kernel

theorem iq2c : negLoOK (invSucc 1 * (lnI2 2).2) = true ∧ negHiOK (invSucc 1 * (lnI2 2).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg2c : (mnegOK (lnI2 2) && slGsOK S1.L (lnI2 2)) = true := by decide +kernel

theorem pt2_in : InIv (pT1r S1 2) (pT1I S1 (lnI2 2) (lnI2 2)) :=
  pT_in S1 2 (vm_in vm2 (lnat_in ln2c)) (lnat_in ln2c) iq2c sg2c

theorem gp2 : Eqv (gwPrimeT S1.adm 2) (ofR (pT1r S1 2)) := gp_sgn S1 2 (lnat_in ln2c) sg2c

theorem vm3 : R.Eqv (R.vonM 4) (R.lnat 1) :=
  vonM_pp 4 2 (by decide) (by decide +kernel) (by decide)

theorem ln3c : lnatOK 3 (lnI2 3).1 (lnI2 3).2 = true := by decide +kernel

theorem iq3c : negLoOK (invSucc 1 * (lnI2 3).2) = true ∧ negHiOK (invSucc 1 * (lnI2 3).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg3c : (mnegOK (lnI2 3) && slGsOK S1.L (lnI2 3)) = true := by decide +kernel

theorem pt3_in : InIv (pT1r S1 3) (pT1I S1 (lnI2 1) (lnI2 3)) :=
  pT_in S1 3 (vm_in vm3 (lnat_in ln1c)) (lnat_in ln3c) iq3c sg3c

theorem gp3 : Eqv (gwPrimeT S1.adm 3) (ofR (pT1r S1 3)) := gp_sgn S1 3 (lnat_in ln3c) sg3c

theorem vm4 : R.Eqv (R.vonM 5) (R.lnat 4) :=
  vonM_pp 5 5 (by decide) (by decide +kernel) (by decide)

theorem ln4c : lnatOK 4 (lnI2 4).1 (lnI2 4).2 = true := by decide +kernel

theorem iq4c : negLoOK (invSucc 1 * (lnI2 4).2) = true ∧ negHiOK (invSucc 1 * (lnI2 4).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg4c : (mnegOK (lnI2 4) && slGsOK S1.L (lnI2 4)) = true := by decide +kernel

theorem pt4_in : InIv (pT1r S1 4) (pT1I S1 (lnI2 4) (lnI2 4)) :=
  pT_in S1 4 (vm_in vm4 (lnat_in ln4c)) (lnat_in ln4c) iq4c sg4c

theorem gp4 : Eqv (gwPrimeT S1.adm 4) (ofR (pT1r S1 4)) := gp_sgn S1 4 (lnat_in ln4c) sg4c

theorem vm5 : R.Eqv (R.vonM 6) (R.ofQ 0) :=
  vonMz 6 (by decide +kernel)

theorem pt5_in : InIv (pT1r S1 5) (0, 0) := pT_zero S1 5 vm5

theorem gp5 : Eqv (gwPrimeT S1.adm 5) (ofR (pT1r S1 5)) := gpS_zero S1 5 vm5

theorem vm6 : R.Eqv (R.vonM 7) (R.lnat 6) :=
  vonM_pp 7 7 (by decide) (by decide +kernel) (by decide)

theorem ln6c : lnatOK 6 (lnI2 6).1 (lnI2 6).2 = true := by decide +kernel

theorem iq6c : negLoOK (invSucc 1 * (lnI2 6).2) = true ∧ negHiOK (invSucc 1 * (lnI2 6).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg6c : (mnegOK (lnI2 6) && slGsOK S1.L (lnI2 6)) = true := by decide +kernel

theorem pt6_in : InIv (pT1r S1 6) (pT1I S1 (lnI2 6) (lnI2 6)) :=
  pT_in S1 6 (vm_in vm6 (lnat_in ln6c)) (lnat_in ln6c) iq6c sg6c

theorem gp6 : Eqv (gwPrimeT S1.adm 6) (ofR (pT1r S1 6)) := gp_sgn S1 6 (lnat_in ln6c) sg6c

theorem vm7 : R.Eqv (R.vonM 8) (R.lnat 1) :=
  vonM_pp 8 2 (by decide) (by decide +kernel) (by decide)

theorem ln7c : lnatOK 7 (lnI2 7).1 (lnI2 7).2 = true := by decide +kernel

theorem iq7c : negLoOK (invSucc 1 * (lnI2 7).2) = true ∧ negHiOK (invSucc 1 * (lnI2 7).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg7c : (mnegOK (lnI2 7) && slGsOK S1.L (lnI2 7)) = true := by decide +kernel

theorem pt7_in : InIv (pT1r S1 7) (pT1I S1 (lnI2 1) (lnI2 7)) :=
  pT_in S1 7 (vm_in vm7 (lnat_in ln1c)) (lnat_in ln7c) iq7c sg7c

theorem gp7 : Eqv (gwPrimeT S1.adm 7) (ofR (pT1r S1 7)) := gp_sgn S1 7 (lnat_in ln7c) sg7c

theorem vm8 : R.Eqv (R.vonM 9) (R.lnat 2) :=
  vonM_pp 9 3 (by decide) (by decide +kernel) (by decide)

theorem ln8c : lnatOK 8 (lnI2 8).1 (lnI2 8).2 = true := by decide +kernel

theorem iq8c : negLoOK (invSucc 1 * (lnI2 8).2) = true ∧ negHiOK (invSucc 1 * (lnI2 8).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg8c : (mnegOK (lnI2 8) && slGsOK S1.L (lnI2 8)) = true := by decide +kernel

theorem pt8_in : InIv (pT1r S1 8) (pT1I S1 (lnI2 2) (lnI2 8)) :=
  pT_in S1 8 (vm_in vm8 (lnat_in ln2c)) (lnat_in ln8c) iq8c sg8c

theorem gp8 : Eqv (gwPrimeT S1.adm 8) (ofR (pT1r S1 8)) := gp_sgn S1 8 (lnat_in ln8c) sg8c

theorem vm9 : R.Eqv (R.vonM 10) (R.ofQ 0) :=
  vonMz 10 (by decide +kernel)

theorem pt9_in : InIv (pT1r S1 9) (0, 0) := pT_zero S1 9 vm9

theorem gp9 : Eqv (gwPrimeT S1.adm 9) (ofR (pT1r S1 9)) := gpS_zero S1 9 vm9

theorem vm10 : R.Eqv (R.vonM 11) (R.lnat 10) :=
  vonM_pp 11 11 (by decide) (by decide +kernel) (by decide)

theorem ln10c : lnatOK 10 (lnI2 10).1 (lnI2 10).2 = true := by decide +kernel

theorem iq10c : negLoOK (invSucc 1 * (lnI2 10).2) = true ∧ negHiOK (invSucc 1 * (lnI2 10).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg10c : (mnegOK (lnI2 10) && slGsOK S1.L (lnI2 10)) = true := by decide +kernel

theorem pt10_in : InIv (pT1r S1 10) (pT1I S1 (lnI2 10) (lnI2 10)) :=
  pT_in S1 10 (vm_in vm10 (lnat_in ln10c)) (lnat_in ln10c) iq10c sg10c

theorem gp10 : Eqv (gwPrimeT S1.adm 10) (ofR (pT1r S1 10)) := gp_sgn S1 10 (lnat_in ln10c) sg10c

theorem vm11 : R.Eqv (R.vonM 12) (R.ofQ 0) :=
  vonMz 12 (by decide +kernel)

theorem pt11_in : InIv (pT1r S1 11) (0, 0) := pT_zero S1 11 vm11

theorem gp11 : Eqv (gwPrimeT S1.adm 11) (ofR (pT1r S1 11)) := gpS_zero S1 11 vm11

theorem vm12 : R.Eqv (R.vonM 13) (R.lnat 12) :=
  vonM_pp 13 13 (by decide) (by decide +kernel) (by decide)

theorem ln12c : lnatOK 12 (lnI2 12).1 (lnI2 12).2 = true := by decide +kernel

theorem iq12c : negLoOK (invSucc 1 * (lnI2 12).2) = true ∧ negHiOK (invSucc 1 * (lnI2 12).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg12c : (mnegOK (lnI2 12) && slGsOK S1.L (lnI2 12)) = true := by decide +kernel

theorem pt12_in : InIv (pT1r S1 12) (pT1I S1 (lnI2 12) (lnI2 12)) :=
  pT_in S1 12 (vm_in vm12 (lnat_in ln12c)) (lnat_in ln12c) iq12c sg12c

theorem gp12 : Eqv (gwPrimeT S1.adm 12) (ofR (pT1r S1 12)) := gp_sgn S1 12 (lnat_in ln12c) sg12c

theorem vm13 : R.Eqv (R.vonM 14) (R.ofQ 0) :=
  vonMz 14 (by decide +kernel)

theorem pt13_in : InIv (pT1r S1 13) (0, 0) := pT_zero S1 13 vm13

theorem gp13 : Eqv (gwPrimeT S1.adm 13) (ofR (pT1r S1 13)) := gpS_zero S1 13 vm13

theorem vm14 : R.Eqv (R.vonM 15) (R.ofQ 0) :=
  vonMz 15 (by decide +kernel)

theorem pt14_in : InIv (pT1r S1 14) (0, 0) := pT_zero S1 14 vm14

theorem gp14 : Eqv (gwPrimeT S1.adm 14) (ofR (pT1r S1 14)) := gpS_zero S1 14 vm14

theorem vm15 : R.Eqv (R.vonM 16) (R.lnat 1) :=
  vonM_pp 16 2 (by decide) (by decide +kernel) (by decide)

theorem ln15c : lnatOK 15 (lnI2 15).1 (lnI2 15).2 = true := by decide +kernel

theorem iq15c : negLoOK (invSucc 1 * (lnI2 15).2) = true ∧ negHiOK (invSucc 1 * (lnI2 15).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg15c : (mnegOK (lnI2 15) && slGsOK S1.L (lnI2 15)) = true := by decide +kernel

theorem pt15_in : InIv (pT1r S1 15) (pT1I S1 (lnI2 1) (lnI2 15)) :=
  pT_in S1 15 (vm_in vm15 (lnat_in ln1c)) (lnat_in ln15c) iq15c sg15c

theorem gp15 : Eqv (gwPrimeT S1.adm 15) (ofR (pT1r S1 15)) := gp_sgn S1 15 (lnat_in ln15c) sg15c

theorem vm16 : R.Eqv (R.vonM 17) (R.lnat 16) :=
  vonM_pp 17 17 (by decide) (by decide +kernel) (by decide)

theorem ln16c : lnatOK 16 (lnI2 16).1 (lnI2 16).2 = true := by decide +kernel

theorem iq16c : negLoOK (invSucc 1 * (lnI2 16).2) = true ∧ negHiOK (invSucc 1 * (lnI2 16).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg16c : (mnegOK (lnI2 16) && slGsOK S1.L (lnI2 16)) = true := by decide +kernel

theorem pt16_in : InIv (pT1r S1 16) (pT1I S1 (lnI2 16) (lnI2 16)) :=
  pT_in S1 16 (vm_in vm16 (lnat_in ln16c)) (lnat_in ln16c) iq16c sg16c

theorem gp16 : Eqv (gwPrimeT S1.adm 16) (ofR (pT1r S1 16)) := gp_sgn S1 16 (lnat_in ln16c) sg16c

theorem vm17 : R.Eqv (R.vonM 18) (R.ofQ 0) :=
  vonMz 18 (by decide +kernel)

theorem pt17_in : InIv (pT1r S1 17) (0, 0) := pT_zero S1 17 vm17

theorem gp17 : Eqv (gwPrimeT S1.adm 17) (ofR (pT1r S1 17)) := gpS_zero S1 17 vm17

theorem vm18 : R.Eqv (R.vonM 19) (R.lnat 18) :=
  vonM_pp 19 19 (by decide) (by decide +kernel) (by decide)

theorem ln18c : lnatOK 18 (lnI2 18).1 (lnI2 18).2 = true := by decide +kernel

theorem iq18c : negLoOK (invSucc 1 * (lnI2 18).2) = true ∧ negHiOK (invSucc 1 * (lnI2 18).1) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem sg18c : (mnegOK (lnI2 18) && slGsOK S1.L (lnI2 18)) = true := by decide +kernel

theorem pt18_in : InIv (pT1r S1 18) (pT1I S1 (lnI2 18) (lnI2 18)) :=
  pT_in S1 18 (vm_in vm18 (lnat_in ln18c)) (lnat_in ln18c) iq18c sg18c

theorem gp18 : Eqv (gwPrimeT S1.adm 18) (ofR (pT1r S1 18)) := gp_sgn S1 18 (lnat_in ln18c) sg18c

theorem vm19 : R.Eqv (R.vonM 20) (R.ofQ 0) :=
  vonMz 20 (by decide +kernel)

theorem pt19_in : InIv (pT1r S1 19) (0, 0) := pT_zero S1 19 vm19

theorem gp19 : Eqv (gwPrimeT S1.adm 19) (ofR (pT1r S1 19)) := gpS_zero S1 19 vm19

abbrev pr1I : Q × Q :=
  iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva ((0, 0)) (pT1I S1 (lnI2 1) (lnI2 1))) (pT1I S1 (lnI2 2) (lnI2 2))) (pT1I S1 (lnI2 1) (lnI2 3))) (pT1I S1 (lnI2 4) (lnI2 4))) (0, 0)) (pT1I S1 (lnI2 6) (lnI2 6))) (pT1I S1 (lnI2 1) (lnI2 7))) (pT1I S1 (lnI2 2) (lnI2 8))) (0, 0)) (pT1I S1 (lnI2 10) (lnI2 10))) (0, 0)) (pT1I S1 (lnI2 12) (lnI2 12))) (0, 0)) (0, 0)) (pT1I S1 (lnI2 1) (lnI2 15))) (pT1I S1 (lnI2 16) (lnI2 16))) (0, 0)) (pT1I S1 (lnI2 18) (lnI2 18))) (0, 0)

theorem pr1_in : InIv (psRw (pT1r S1) 19) pr1I :=
  iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (pt0_in) pt1_in) pt2_in) pt3_in) pt4_in) pt5_in) pt6_in) pt7_in) pt8_in) pt9_in) pt10_in) pt11_in) pt12_in) pt13_in) pt14_in) pt15_in) pt16_in) pt17_in) pt18_in) pt19_in

theorem gp_all : ∀ m, m ≤ 19 → Eqv (gwPrimeT S1.adm m) (ofR (pT1r S1 m))
  | 0, _ => gp0
  | 1, _ => gp1
  | 2, _ => gp2
  | 3, _ => gp3
  | 4, _ => gp4
  | 5, _ => gp5
  | 6, _ => gp6
  | 7, _ => gp7
  | 8, _ => gp8
  | 9, _ => gp9
  | 10, _ => gp10
  | 11, _ => gp11
  | 12, _ => gp12
  | 13, _ => gp13
  | 14, _ => gp14
  | 15, _ => gp15
  | 16, _ => gp16
  | 17, _ => gp17
  | 18, _ => gp18
  | 19, _ => gp19
  | _ + 20, h => absurd h (by omega)

/-! ## Beyond the last knot -/

theorem e3_le21 : R.Le (R.exp (R.ofQ (mq 3))) (R.ofQ (mq 21)) :=
  R.le_trans (R.exp_ofQ_le (mq 3) (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))

theorem gp_big (m : Nat) (hm : 19 < m) : Eqv (gwPrimeT S1.adm m) (ofR (R.ofQ 0)) := by
  have h3 : R.Le (R.ofQ (mq 3)) (R.lnat m) :=
    R.le_trans (lnat_ge_of (d := 20) e3_le21) (R.lnat_le (by omega))
  refine spPrimeT_zero S1 m ⟨by decide, R.le_trans (R.ofQ_le (by decide)) h3, by decide,
    R.le_trans (R.ofQ_le (by decide)) h3, by decide, h3, trivial⟩

theorem dsum_cle1 {f g : Nat → Cx} : ∀ N, (∀ m, m ≤ N → Eqv (f m) (g m)) → Eqv (dsum f N) (dsum g N)
  | 0, h => h 0 (Nat.le_refl _)
  | N + 1, h => add_respects (dsum_cle1 N fun m hm => h m (Nat.le_succ_of_le hm)) (h (N + 1) (Nat.le_refl _))

/-- **The prime part of `S₁`**: `gwLam S1.adm = Σ_{m ≤ 19} pT1r S1 m`. -/
theorem gwLam_S1 : Eqv (gwLam S1.adm) (ofR (psRw (pT1r S1) 19)) :=
  eqv_trans (gwLam_sum S1.adm gp_big) (eqv_trans (dsum_cle1 19 gp_all) (dsum_r _ 19))

end Cx

end TDLean.Constructive
