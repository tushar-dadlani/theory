/-
  TDLean.Spectral.PerronSeriesInt

  ORACLE: spectral-theory/PerronSeriesInt.v

  WHAT IS PROVED. All 12 Rocq results. The headline `Cintf_series` is termwise integration
  of a Weierstrass-M convergent series of continuous `ℂ`-valued functions on `[a, b]`: if
  `‖f n t‖ ≤ M n` on `[a, b]`, `Σ M n → SM`, and `Σ f n t → S t` pointwise on `[a, b]` with
  `S` continuous, then `Σ_n ∫ₐᵇ f n → ∫ₐᵇ S`. Helpers: `Cmod_C0`, `Ccont_minus`,
  `Cmod_Cminus_sym`, `Cpsum_shift_bound` (partial sums of `g` move by at most those of a
  majorant), `Un_cv_const`, `Un_cv_shift`, and in the section `Mnn`, `sum_M_le`,
  `partial_cont`, `Cintf_Cpsum` (integral of a finite sum), `tail_bound`.

  TRANSCRIPTION (DICTIONARY). `C` is `ℂ`, `Cmod` is `‖·‖`, `Ccont` is `Continuous`, `Cintf f a b`
  is `∫ t in a..b, f t`, `Cpsum g N = ∑ i ∈ range (N + 1), g i`, `sum_f_R0` likewise,
  `Un_cv`/`Cseries_cv` are `Tendsto` of the partial sums `∑ i ∈ range N` (`CSeries.Cseries_cv_iff`,
  `CSeries.Un_cv_sum_f_R0_iff`).

  MATHLIB IDENTIFICATIONS. The series also converges unconditionally:
  `Cintf_series_hasSum : HasSum (fun n ↦ ∫ₐᵇ f n) (∫ₐᵇ S)` (summable by `‖∫ f n‖ ≤ M n (b − a)`);
  this is the special case of mathlib's `intervalIntegral.hasSum_integral_of_dominated_convergence`
  with constant bounds. The ML step is `intervalIntegral.norm_integral_le_of_norm_le_const`
  (no factor `2`, cf. `CIntegral2.Cintf_ML_sharp`).

  FINDINGS. All true as stated, not vacuous. Continuity of `S` is a hypothesis in Rocq; it is
  in fact implied on `[a, b]` by uniform convergence, but the hypothesis is kept. "Perron" in
  the name refers to an intended use (the interchange behind
  `(1/2π)∫ Φ(s) x^s/s = Σ Λ(n) V(n)`), which is not in the file.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CSegInt

namespace TDLean.Spectral.PerronSeriesInt

open Filter Topology Finset MeasureTheory

/-- ORACLE: spectral-theory/PerronSeriesInt.v : Cmod_C0. -/
theorem Cmod_C0 : ‖(0 : ℂ)‖ = 0 := norm_zero

/-- ORACLE: spectral-theory/PerronSeriesInt.v : Ccont_minus. -/
theorem Ccont_minus {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun u => g u - h u := hg.sub hh

/-- ORACLE: spectral-theory/PerronSeriesInt.v : Cmod_Cminus_sym. -/
theorem Cmod_Cminus_sym (a b : ℂ) : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b

/-- ORACLE: spectral-theory/PerronSeriesInt.v : Cpsum_shift_bound. -/
theorem Cpsum_shift_bound (g : ℕ → ℂ) (Mg : ℕ → ℝ) (Hg : ∀ n, ‖g n‖ ≤ Mg n) (N k : ℕ) :
    ‖∑ i ∈ range (N + k + 1), g i - ∑ i ∈ range (N + 1), g i‖ ≤
      ∑ i ∈ range (N + k + 1), Mg i - ∑ i ∈ range (N + 1), Mg i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show N + (k + 1) + 1 = N + k + 1 + 1 by omega, sum_range_succ g, sum_range_succ Mg,
      show ∑ i ∈ range (N + k + 1), g i + g (N + k + 1) - ∑ i ∈ range (N + 1), g i =
        (∑ i ∈ range (N + k + 1), g i - ∑ i ∈ range (N + 1), g i) + g (N + k + 1) by ring]
    refine (norm_add_le _ _).trans ?_
    linarith [Hg (N + k + 1)]

/-- ORACLE: spectral-theory/PerronSeriesInt.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/PerronSeriesInt.v : Un_cv_shift. -/
theorem Un_cv_shift (u : ℕ → ℝ) (l : ℝ) (N : ℕ) (Hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun k => u (N + k)) atTop (𝓝 l) :=
  Hu.comp ((tendsto_add_atTop_nat N).congr fun k => add_comm k N)

section CintfSeries

variable (f : ℕ → ℝ → ℂ) (S : ℝ → ℂ) (a b : ℝ) (M : ℕ → ℝ) (SM : ℝ)
  (Hab : a ≤ b) (Hfc : ∀ n, Continuous (f n)) (HSc : Continuous S)
  (Hbd : ∀ n t, a ≤ t ∧ t ≤ b → ‖f n t‖ ≤ M n)
  (HMcv : Tendsto (fun N => ∑ i ∈ range N, M i) atTop (𝓝 SM))
  (Hptw : ∀ t, a ≤ t ∧ t ≤ b → Tendsto (fun N => ∑ n ∈ range N, f n t) atTop (𝓝 (S t)))

include Hab Hbd in
/-- ORACLE: spectral-theory/PerronSeriesInt.v : Mnn. -/
theorem Mnn (n : ℕ) : 0 ≤ M n := (norm_nonneg _).trans (Hbd n a ⟨le_rfl, Hab⟩)

include Hab Hbd HMcv in
/-- ORACLE: spectral-theory/PerronSeriesInt.v : sum_M_le. -/
theorem sum_M_le (N : ℕ) : ∑ i ∈ range (N + 1), M i ≤ SM := by
  have hmono : Monotone fun N => ∑ i ∈ range N, M i :=
    monotone_nat_of_le_succ fun n => by
      rw [sum_range_succ]; linarith [Mnn f a b M Hab Hbd n]
  exact hmono.ge_of_tendsto HMcv (N + 1)

include Hfc in
/-- ORACLE: spectral-theory/PerronSeriesInt.v : partial_cont. -/
theorem partial_cont (N : ℕ) : Continuous fun t => ∑ n ∈ range (N + 1), f n t :=
  continuous_finset_sum _ fun n _ => Hfc n

include Hfc in
/-- ORACLE: spectral-theory/PerronSeriesInt.v : Cintf_Cpsum. -/
theorem Cintf_Cpsum (N : ℕ) :
    ∫ t in a..b, ∑ n ∈ range (N + 1), f n t = ∑ n ∈ range (N + 1), ∫ t in a..b, f n t :=
  intervalIntegral.integral_finset_sum fun n _ => (Hfc n).intervalIntegrable a b

include Hbd HMcv Hptw in
/-- ORACLE: spectral-theory/PerronSeriesInt.v : tail_bound. -/
theorem tail_bound (N : ℕ) (t : ℝ) (Ht : a ≤ t ∧ t ≤ b) :
    ‖S t - ∑ n ∈ range (N + 1), f n t‖ ≤ SM - ∑ i ∈ range (N + 1), M i := by
  have hsh : Tendsto (fun k : ℕ => N + k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  have h1 : Tendsto (fun k => ‖∑ n ∈ range (N + k + 1), f n t - ∑ n ∈ range (N + 1), f n t‖)
      atTop (𝓝 ‖S t - ∑ n ∈ range (N + 1), f n t‖) :=
    (((Hptw t Ht).comp hsh).sub_const _).norm
  have h2 : Tendsto (fun k => ∑ i ∈ range (N + k + 1), M i - ∑ i ∈ range (N + 1), M i)
      atTop (𝓝 (SM - ∑ i ∈ range (N + 1), M i)) :=
    (HMcv.comp hsh).sub_const _
  exact le_of_tendsto_of_tendsto' h1 h2 fun k =>
    Cpsum_shift_bound (fun n => f n t) M (fun n => Hbd n t Ht) N k

include Hab Hfc HSc Hbd HMcv Hptw in
/-- ORACLE: spectral-theory/PerronSeriesInt.v : Cintf_series.
    `Σ_n ∫ₐᵇ f n → ∫ₐᵇ S` (partial-sum convergence, Rocq's `Cseries_cv`). -/
theorem Cintf_series :
    Tendsto (fun N => ∑ n ∈ range N, ∫ t in a..b, f n t) atTop (𝓝 (∫ t in a..b, S t)) := by
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have hR : Tendsto (fun N => (SM - ∑ i ∈ range (N + 1), M i) * (b - a)) atTop (𝓝 0) := by
    have := ((HMcv.comp (tendsto_add_atTop_nat 1)).const_sub SM).mul_const (b - a)
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hR
  rw [← Cintf_Cpsum f a b Hfc, ← intervalIntegral.integral_sub
    ((partial_cont f Hfc N).intervalIntegrable a b) (HSc.intervalIntegrable a b)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := SM - ∑ i ∈ range (N + 1), M i)
    (f := fun t => ∑ n ∈ range (N + 1), f n t - S t) (fun t ht => by
      rw [Set.uIoc_of_le Hab] at ht
      rw [norm_sub_rev]
      exact tail_bound f S a b M SM Hbd HMcv Hptw N t ⟨ht.1.le, ht.2⟩)
  rwa [abs_of_nonneg (by linarith)] at h

include Hab Hfc HSc Hbd HMcv Hptw in
/-- Unconditional convergence: `HasSum (fun n ↦ ∫ₐᵇ f n) (∫ₐᵇ S)`. -/
theorem Cintf_series_hasSum : HasSum (fun n => ∫ t in a..b, f n t) (∫ t in a..b, S t) := by
  have hM0 := Mnn f a b M Hab Hbd
  have hmono : Monotone fun N => ∑ i ∈ range N, M i :=
    monotone_nat_of_le_succ fun n => by rw [sum_range_succ]; linarith [hM0 n]
  have hMs : Summable M :=
    summable_of_sum_range_le hM0 fun n => hmono.ge_of_tendsto HMcv n
  have hs : Summable fun n => ∫ t in a..b, f n t := by
    refine (hMs.mul_right (b - a)).of_norm_bounded fun n => ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := M n) (f := f n) fun t ht => by
        rw [Set.uIoc_of_le Hab] at ht; exact Hbd n t ⟨ht.1.le, ht.2⟩
    rwa [abs_of_nonneg (by linarith)] at h
  have := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (Cintf_series f S a b M SM Hab Hfc HSc Hbd HMcv Hptw)
  rw [← this]; exact hs.hasSum

end CintfSeries

end TDLean.Spectral.PerronSeriesInt
