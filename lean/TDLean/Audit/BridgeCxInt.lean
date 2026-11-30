/-
  TDLean.Audit.BridgeCxInt -- **tower integrals over `[0, 1]` are mathlib interval integrals**.

  The tower's integral is data: a real `I` with a modulus `δ` such that every left Riemann sum of
  mesh `≤ 1/(δ k + 1)` is within `|b − a|/(k+1)` of `I` (`R.IsIntegralOn`, `Constructive/FTC`).
  For `f` uniformly continuous on `[−M, M]` (`R.UCOn`), the classical function
  `F x = toReal (f (ofReal x))` is uniformly continuous with the same modulus, its left Riemann
  sums are the images of the tower's (`toReal_RS`), and a continuous function's Riemann sums of
  mesh `1/(N+1)` are within its oscillation of `∫₀¹ F` (`rs_close`). Hence:

  * **`toReal_of_isIntegralOn`**: `toReal I = ∫ x in 0..1, toReal (f (ofReal x))`;
  * **`toReal_integral01`**: the same for `R.integral`;
  * **`toC_intI01`**: `toC (Cx.intI g hg _ _) = ∫ x in 0..1, toC (g (ofReal x))` for the tower's
    complex integral over `[0, 1]`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeCxHolo
import TDLean.Constructive.CxIntervalInt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology

/-! ## Classical: Riemann sums of a uniformly continuous function -/

theorem rs_close {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1)) {ε : ℝ} (N : ℕ)
    (hε : ∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → |x - y| ≤ 1 / ((N : ℝ) + 1) →
      |F x - F y| ≤ ε) :
    |(∫ x in (0 : ℝ)..1, F x) -
      ∑ i ∈ Finset.range (N + 1), F (i / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1))| ≤ ε := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set t : ℕ → ℝ := fun i => i / ((N : ℝ) + 1)
  have ht0 : t 0 = 0 := by simp [t]
  have ht1 : t (N + 1) = 1 := by simp only [t]; push_cast; field_simp
  have htm : ∀ i, i ≤ N + 1 → t i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hN]; exact_mod_cast hi
  have hstep : ∀ i, t (i + 1) - t i = 1 / ((N : ℝ) + 1) := fun i => by
    simp only [t]; push_cast; field_simp; ring
  have hsub : ∀ i, i < N + 1 → Set.uIcc (t i) (t (i + 1)) ⊆ Set.Icc 0 1 := fun i hi => by
    rw [Set.uIcc_of_le (by linarith [hstep i, one_div_pos.2 hN])]
    exact Set.Icc_subset_Icc (htm i hi.le).1 (htm (i + 1) hi).2
  have hint : ∀ i, i < N + 1 → IntervalIntegrable F MeasureTheory.volume (t i) (t (i + 1)) :=
    fun i hi => (hF.mono (hsub i hi)).intervalIntegrable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ht0, ht1] at hsum
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpiece : ∀ i ∈ Finset.range (N + 1),
      |(∫ x in t i..t (i + 1), F x) - F (i / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1))| ≤
        ε * (1 / ((N : ℝ) + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hc : (∫ x in t i..t (i + 1), F x) - F (t i) * (1 / ((N : ℝ) + 1)) =
        ∫ x in t i..t (i + 1), (F x - F (t i)) := by
      rw [intervalIntegral.integral_sub (hint i hi) intervalIntegrable_const,
        intervalIntegral.integral_const, hstep, smul_eq_mul]
      ring
    show |(∫ x in t i..t (i + 1), F x) - F (t i) * (1 / ((N : ℝ) + 1))| ≤ _
    rw [hc, ← hstep i, ← abs_of_pos (show 0 < t (i + 1) - t i by
      rw [hstep]; exact one_div_pos.2 hN)]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Real.norm_eq_abs]
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := hsub i hi (Set.uIoc_subset_uIcc hx)
    rw [Set.uIoc_of_le (by linarith [hstep i, one_div_pos.2 hN])] at hx
    refine hε x (t i) hx' (htm i hi.le) ?_
    rw [_root_.abs_of_nonneg (by linarith [hx.1]), ← hstep i]; linarith [hx.2]
  refine (Finset.sum_le_sum hpiece).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp

/-! ## The tower side -/

theorem toReal_sumR (g : ℕ → R) :
    ∀ n, toReal (R.sumR g n) = ∑ i ∈ Finset.range (n + 1), toReal (g i)
  | 0 => by simp [R.sumR]
  | n + 1 => by
    show toReal (R.sumR g n + g (n + 1)) = _
    rw [toReal_add, toReal_sumR g n, Finset.sum_range_succ _ (n + 1)]

theorem qR_step01 (N : ℕ) : qR (R.step 0 1 N) = 1 / ((N : ℝ) + 1) := by
  show qR ((1 - 0) * invSucc N) = _
  rw [qR_mul, qR_sub, qR_invSucc]
  have h0 : qR (0 : Q) = 0 := by show ((0 : Int) : ℝ) / ((1 : Nat) : ℝ) = 0; simp
  have h1 : qR (1 : Q) = 1 := by show ((1 : Int) : ℝ) / ((1 : Nat) : ℝ) = 1; simp
  rw [h0, h1]; ring

theorem qR_pt01 (N i : ℕ) : qR (R.pt 0 1 N i) = i / ((N : ℝ) + 1) := by
  show qR (0 + Q.ofInt (i : Int) * R.step 0 1 N) = _
  rw [qR_add, qR_mul, qR_step01, qR_ofInt]
  have h0 : qR (0 : Q) = 0 := by show ((0 : Int) : ℝ) / ((1 : Nat) : ℝ) = 0; simp
  rw [h0]; push_cast; ring

section
variable {f : R → R} {M : ℕ} {ω : ℕ → ℕ}

/-- The classical image of a tower function. -/
noncomputable def clF (f : R → R) (x : ℝ) : ℝ := toReal (f (ofReal x))

theorem clF_uc (hf : R.UCOn f M ω) (k : ℕ) {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hxy : |x - y| ≤ 1 / ((ω k : ℝ) + 1)) : |clF f x - clF f y| ≤ 1 / ((k : ℝ) + 1) := by
  have h := hf k (ofReal x) (ofReal y)
    (by rw [le_iff, toReal_abs, toReal_ofReal, toReal_ofQ, qR_mq']; exact hx)
    (by rw [le_iff, toReal_abs, toReal_ofReal, toReal_ofQ, qR_mq']; exact hy)
    (by rw [le_iff, toReal_abs, toReal_add, toReal_neg, toReal_ofReal, toReal_ofReal,
      toReal_ofQ, qR_invSucc, ← sub_eq_add_neg]; exact hxy)
  rw [le_iff, toReal_abs, toReal_add, toReal_neg, toReal_ofQ, qR_invSucc,
    ← sub_eq_add_neg] at h
  exact h

/-- A uniformly continuous tower function respects `R.Eqv` on `[−M, M]`. -/
theorem uc_respects (hf : R.UCOn f M ω) {x y : R} (hx : |toReal x| ≤ M) (hy : |toReal y| ≤ M)
    (hxy : toReal x = toReal y) : toReal (f x) = toReal (f y) := by
  have hb : ∀ k : ℕ, |toReal (f x) - toReal (f y)| ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have h := hf k x y
      (by rw [le_iff, toReal_abs, toReal_ofQ, qR_mq']; exact hx)
      (by rw [le_iff, toReal_abs, toReal_ofQ, qR_mq']; exact hy)
      (by rw [le_iff, toReal_abs, toReal_add, toReal_neg, toReal_ofQ, qR_invSucc, hxy]
          simp only [add_neg_cancel, abs_zero]; positivity)
    rw [le_iff, toReal_abs, toReal_add, toReal_neg, toReal_ofQ, qR_invSucc,
      ← sub_eq_add_neg] at h
    exact h
  have : |toReal (f x) - toReal (f y)| ≤ 0 := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [hb k]
  linarith [abs_nonneg (toReal (f x) - toReal (f y)), abs_sub_lt_iff.1 (lt_of_le_of_lt this
    (show (0 : ℝ) < 1 by norm_num)), abs_le.1 this]

theorem clF_continuousOn (hf : R.UCOn f M ω) (hM : 1 ≤ M) : ContinuousOn (clF f) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((ω k : ℝ) + 1), by positivity, fun a ha hab => ?_⟩
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (clF_uc hf k ?_ ?_ (le_of_lt (by rwa [Real.dist_eq] at hab))) hk
  · rw [_root_.abs_of_nonneg ha.1]; linarith [ha.2]
  · rw [_root_.abs_of_nonneg hb.1]; linarith [hb.2]

theorem toReal_RS01 (hf : R.UCOn f M ω) (hM : 1 ≤ M) (N : ℕ) :
    toReal (R.RS f 0 1 N) =
      ∑ i ∈ Finset.range (N + 1), clF f (i / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) := by
  unfold R.RS
  rw [toReal_sumR]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [toReal_mul, toReal_ofQ, qR_step01]
  congr 1
  unfold clF
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hi' : (i : ℝ) ≤ (N : ℝ) + 1 := by
    rw [Finset.mem_range] at hi; exact_mod_cast hi.le
  have hb : |(i : ℝ) / ((N : ℝ) + 1)| ≤ M := by
    rw [_root_.abs_of_nonneg (by positivity)]
    exact ((div_le_one hN).2 hi').trans hM'
  refine uc_respects hf ?_ ?_ ?_
  · rw [toReal_ofQ, qR_pt01]; exact hb
  · rw [toReal_ofReal]; exact hb
  · rw [toReal_ofQ, qR_pt01, toReal_ofReal]

/-- **A tower integral over `[0, 1]` is the mathlib integral.** -/
theorem toReal_of_isIntegralOn (hf : R.UCOn f M ω) (hM : 1 ≤ M) {I : R} {δ : ℕ → ℕ}
    (hI : R.IsIntegralOn f 0 1 I δ) : toReal I = ∫ x in (0 : ℝ)..1, clF f x := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hb : ∀ k : ℕ, |toReal I - ∫ x in (0 : ℝ)..1, clF f x| ≤ 2 / ((k : ℝ) + 1) := fun k => by
    set N := δ k + ω k
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmesh : Q.Le (Q.abs (R.step 0 1 N)) (invSucc (δ k)) := by
      rw [qR_le, qR_abs, qR_step01, qR_invSucc, abs_of_pos (one_div_pos.2 hN)]
      gcongr; exact_mod_cast Nat.le_add_right _ _
    have h1 := le_iff.1 (hI k N hmesh)
    rw [toReal_abs, toReal_add, toReal_neg, toReal_ofQ, qR_mul, qR_invSucc, qR_abs, qR_sub,
      toReal_RS01 hf hM] at h1
    have e01 : |qR (1 : Q) - qR (0 : Q)| = 1 := by
      have h0 : qR (0 : Q) = 0 := by show ((0 : Int) : ℝ) / ((1 : Nat) : ℝ) = 0; simp
      have h1 : qR (1 : Q) = 1 := by show ((1 : Int) : ℝ) / ((1 : Nat) : ℝ) = 1; simp
      rw [h0, h1]; norm_num
    rw [e01, mul_one, ← sub_eq_add_neg] at h1
    have h2 := rs_close (clF_continuousOn hf hM) N (ε := 1 / ((k : ℝ) + 1))
      fun x y hx hy hxy => clF_uc hf k (by rw [_root_.abs_of_nonneg hx.1]; linarith [hx.2])
        (by rw [_root_.abs_of_nonneg hy.1]; linarith [hy.2])
        (hxy.trans (by gcongr; exact_mod_cast Nat.le_add_left _ _))
    have := abs_sub_le (toReal I) (∑ i ∈ Finset.range (N + 1),
      clF f (i / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1))) (∫ x in (0 : ℝ)..1, clF f x)
    rw [abs_sub_comm] at h2
    have e : (2 : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    linarith
  have : |toReal I - ∫ x in (0 : ℝ)..1, clF f x| ≤ 0 := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    have := hb k
    have e : (2 : ℝ) / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
    linarith
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem toReal_integral01 (hf : R.UCOn f M ω) (hM : 1 ≤ M) (ha : Q.Le (Q.abs 0) (mq M))
    (hb : Q.Le (Q.abs 1) (mq M)) :
    toReal (R.integral hf ha hb) = ∫ x in (0 : ℝ)..1, clF f x :=
  toReal_of_isIntegralOn hf hM (R.integral_spec hf ha hb)

end

/-- **The tower's complex integral over `[0, 1]` is the mathlib integral.** -/
theorem toC_intI01 {g : R → Cx} {ω : ℕ → ℕ} (hg : Cx.UCI g 1 ω) :
    toC (Cx.intI g hg Cx.q_abs0 Cx.q_abs1) = ∫ x in (0 : ℝ)..1, toC (g (ofReal x)) := by
  have hre := toReal_integral01 (Cx.reUCI hg) le_rfl Cx.q_abs0 Cx.q_abs1
  have him := toReal_integral01 (Cx.imUCI hg) le_rfl Cx.q_abs0 Cx.q_abs1
  have c1 : ContinuousOn (clF fun y => (g y).re) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact clF_continuousOn (Cx.reUCI hg) le_rfl
  have c2 : ContinuousOn (clF fun y => (g y).im) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact clF_continuousOn (Cx.imUCI hg) le_rfl
  have cre : IntervalIntegrable (fun x => ((clF (fun y => (g y).re) x : ℝ) : ℂ))
      MeasureTheory.volume 0 1 := (Complex.continuous_ofReal.comp_continuousOn c1).intervalIntegrable
  have cim : IntervalIntegrable (fun x => ((clF (fun y => (g y).im) x : ℝ) : ℂ))
      MeasureTheory.volume 0 1 := (Complex.continuous_ofReal.comp_continuousOn c2).intervalIntegrable
  have e : (fun x => toC (g (ofReal x))) =
      fun x => ((clF (fun y => (g y).re) x : ℝ) : ℂ) + Complex.I *
        ((clF (fun y => (g y).im) x : ℝ) : ℂ) := by
    funext x; apply Complex.ext <;> simp [clF, toC]
  have hI : (∫ x in (0 : ℝ)..1, Complex.I * ((clF (fun y => (g y).im) x : ℝ) : ℂ)) =
      Complex.I * ∫ x in (0 : ℝ)..1, ((clF (fun y => (g y).im) x : ℝ) : ℂ) := by
    set_option backward.isDefEq.respectTransparency false in
    exact intervalIntegral.integral_const_mul _ _
  rw [e, intervalIntegral.integral_add cre (cim.const_mul _), hI]
  simp only [intervalIntegral.integral_ofReal]
  rw [← hre, ← him]
  apply Complex.ext <;> simp [toC, Cx.intI]

end TDLean.Audit.BridgeCx

/-- info: 'TDLean.Audit.BridgeCx.toC_intI01' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.toC_intI01
