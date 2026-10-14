/-
  TDLean.Spectral.LnLnLimits

  ORACLE: spectral-theory/LnLnLimits.v

  WHAT IS PROVED. All three Rocq results, along `N : ℕ → ∞`:
  `√(log N) → ∞` (`cv_infty_sqrt_ln`), `1/√(log N) → 0` (`inv_sqrt_ln_cv0`) and
  `log log N / log N → 0` (`lnln_over_ln_cv0`).

  TRANSCRIPTION. `cv_infty u` is `Tendsto u atTop atTop` (`CoqReals.cv_infty_iff`), `Un_cv u l`
  is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`), `INR N` is `(N : ℝ)`, `ln` is `Real.log`
  and `sqrt` is `Real.sqrt` (all agree with Rocq at the small `N` where `log N ≤ 0`).

  MATHLIB IDENTIFICATIONS AND BEYOND ROCQ. `lnln_over_ln_cv0` is `LnLimits.ln_over_x_tendsto`
  (`log x / x → 0`) composed with `log N → ∞`; Rocq squeezes it with `log u ≤ 2√u`, and that
  squeeze is kept as `lnln_over_ln_le`. The real-variable forms `√(log x) → ∞` and
  `log log x / log x → 0` as `x → ∞` are `sqrt_log_tendsto_atTop`, `loglog_div_log_tendsto`.
  `cv_infty_sqrt_ln_coq`, `lnln_over_ln_cv0_coq` give the Rocq `cv_infty` / `Un_cv` forms.

  FINDINGS. All true; none vacuous. The header's "sharp PNT upper bound" is not in this file.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LnLimits
import TDLean.Spectral.GammaFunction
import TDLean.Spectral.GaussCauchy
import TDLean.Spectral.GaussValue

namespace TDLean.Spectral.LnLnLimits

open Filter Topology

/-- Real variable: `√(log x) → ∞` as `x → ∞`. -/
theorem sqrt_log_tendsto_atTop : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop

/-- ORACLE: spectral-theory/LnLnLimits.v : cv_infty_sqrt_ln. `√(log N) → ∞`. -/
theorem cv_infty_sqrt_ln : Tendsto (fun N : ℕ => Real.sqrt (Real.log N)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp LnLimits.cv_infty_ln

/-- `cv_infty_sqrt_ln` in Rocq's `cv_infty` form. -/
theorem cv_infty_sqrt_ln_coq : CoqReals.cv_infty (fun N : ℕ => Real.sqrt (Real.log N)) :=
  (CoqReals.cv_infty_iff _).2 cv_infty_sqrt_ln

/-- ORACLE: spectral-theory/LnLnLimits.v : inv_sqrt_ln_cv0. `1/√(log N) → 0`. -/
theorem inv_sqrt_ln_cv0 : Tendsto (fun N : ℕ => (Real.sqrt (Real.log N))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp cv_infty_sqrt_ln

/-- Real variable: `log log x / log x → 0` as `x → ∞`. -/
theorem loglog_div_log_tendsto :
    Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
  LnLimits.ln_over_x_tendsto.comp Real.tendsto_log_atTop

/-- ORACLE: spectral-theory/LnLnLimits.v : lnln_over_ln_cv0. `log log N / log N → 0`. -/
theorem lnln_over_ln_cv0 :
    Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (𝓝 0) :=
  LnLimits.ln_over_x_tendsto.comp LnLimits.cv_infty_ln

/-- `lnln_over_ln_cv0` in Rocq's `Un_cv` form. -/
theorem lnln_over_ln_cv0_coq :
    CoqReals.Un_cv (fun N : ℕ => Real.log (Real.log N) / Real.log N) 0 :=
  (CoqReals.Un_cv_iff _ _).2 lnln_over_ln_cv0

/-- The Rocq squeeze: `0 ≤ log log N / log N ≤ 2/√(log N)` once `log N ≥ 1`. -/
theorem lnln_over_ln_le (N : ℕ) (hN : 1 ≤ Real.log N) :
    0 ≤ Real.log (Real.log N) / Real.log N ∧
      Real.log (Real.log N) / Real.log N ≤ 2 * (Real.sqrt (Real.log N))⁻¹ := by
  have hl : 0 < Real.log N := by linarith
  have hs : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.2 hl
  have hsq : Real.sqrt (Real.log N) * Real.sqrt (Real.log N) = Real.log N :=
    Real.mul_self_sqrt hl.le
  refine ⟨div_nonneg (Real.log_nonneg hN) hl.le, ?_⟩
  rw [← div_eq_mul_inv]
  apply LnLimits.div_le_div _ _ _ _ hl hs
  nlinarith [ChebyshevPrime.ln_le_2sqrt _ hl]

end TDLean.Spectral.LnLnLimits
