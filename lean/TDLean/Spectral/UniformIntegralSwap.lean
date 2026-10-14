/-
  TDLean.Spectral.UniformIntegralSwap

  ORACLE: spectral-theory/UniformIntegralSwap.v

  WHAT IS ACTUALLY PROVED. If `fₙ → g` uniformly on `[a, b]` (`a ≤ b`) and all `fₙ`, `g` are
  integrable on `[a, b]`, then `∫_a^b fₙ → ∫_a^b g` (`RiemannInt_unif_limit`), via
  `|∫ fₙ − ∫ g| ≤ ∫ |fₙ − g| ≤ ε (b − a)`.

  TRANSCRIPTION. Coq's `Riemann_integrable f a b` ↦ `IntervalIntegrable f volume a b`
  (Lebesgue). Every Riemann-integrable function is Lebesgue-integrable on a bounded
  interval, so the Lean hypothesis is weaker and the Lean theorem at least as strong.
  `RiemannInt` ↦ `∫ x in a..b`, `Un_cv` ↦ `Tendsto _ atTop (𝓝 _)`.

  IDENTIFICATION. Coq's `Unif_conv fn g a b` (with `≤ ε`) is exactly mathlib's
  `TendstoUniformlyOn fn g atTop (Icc a b)` (`Unif_conv_iff_tendstoUniformlyOn`); the
  bundled version of the main result is `tendsto_integral_of_tendstoUniformlyOn`.

  FINDINGS. Correct as stated. The hypothesis `a ≤ b` is unnecessary in the Lean
  formulation once uniform convergence is taken on `uIcc a b`
  (`tendsto_integral_of_tendstoUniformlyOn_uIcc`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace TDLean.Spectral.UniformIntegralSwap

open Filter Topology Set MeasureTheory intervalIntegral

/-- ORACLE: spectral-theory/UniformIntegralSwap.v : Unif_conv. -/
def Unif_conv (fn : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ x, a ≤ x ∧ x ≤ b → |fn n x - g x| ≤ ε

/-- IDENTIFICATION: `Unif_conv` is mathlib's uniform convergence on `Icc a b`. -/
theorem Unif_conv_iff_tendstoUniformlyOn (fn : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ) :
    Unif_conv fn g a b ↔ TendstoUniformlyOn fn g atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn x hx).trans_lt (half_lt_self hε)
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨N, fun n hn x hx => ?_⟩
    have := hN n hn x hx
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le

/-- The general swap: uniform convergence on `uIcc a b` and integrability give convergence of
  the interval integrals (no order hypothesis on `a, b`). -/
theorem tendsto_integral_of_tendstoUniformlyOn_uIcc {fn : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (prn : ∀ n, IntervalIntegrable (fn n) volume a b) (prg : IntervalIntegrable g volume a b)
    (h : TendstoUniformlyOn fn g atTop (uIcc a b)) :
    Tendsto (fun n => ∫ x in a..b, fn n x) atTop (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hd : 0 < ε / (|b - a| + 1) := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp h) _ hd)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (prn n) prg]
  have hbound : ∀ x ∈ uIoc a b, ‖fn n x - g x‖ ≤ ε / (|b - a| + 1) := by
    intro x hx
    have := hN n hn x (uIoc_subset_uIcc hx)
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  rw [← Real.norm_eq_abs]
  calc ‖∫ x in a..b, fn n x - g x‖ ≤ ε / (|b - a| + 1) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg (b - a)]

/-- Bundled form of the main result for `a ≤ b`. -/
theorem tendsto_integral_of_tendstoUniformlyOn {fn : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (prn : ∀ n, IntervalIntegrable (fn n) volume a b)
    (prg : IntervalIntegrable g volume a b) (h : TendstoUniformlyOn fn g atTop (Icc a b)) :
    Tendsto (fun n => ∫ x in a..b, fn n x) atTop (𝓝 (∫ x in a..b, g x)) :=
  tendsto_integral_of_tendstoUniformlyOn_uIcc prn prg (by rwa [uIcc_of_le hab])

/-- ORACLE: spectral-theory/UniformIntegralSwap.v : RiemannInt_unif_limit. With
  Lebesgue-integrability hypotheses (weaker than Riemann-integrability). -/
theorem RiemannInt_unif_limit (fn : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (prn : ∀ n, IntervalIntegrable (fn n) volume a b) (prg : IntervalIntegrable g volume a b)
    (hu : Unif_conv fn g a b) :
    Tendsto (fun n => ∫ x in a..b, fn n x) atTop (𝓝 (∫ x in a..b, g x)) :=
  tendsto_integral_of_tendstoUniformlyOn hab prn prg
    ((Unif_conv_iff_tendstoUniformlyOn fn g a b).mp hu)

end TDLean.Spectral.UniformIntegralSwap
