/-
  TDLean.Spectral.LnLimits

  ORACLE: spectral-theory/LnLimits.v

  WHAT IS PROVED. All five Rocq results, along `N : ℕ → ∞`:
  `log N → ∞` (`cv_infty_ln`), `1/√N → 0` (`inv_sqrt_cv0`), `1/log N → 0` (`inv_ln_cv0`),
  `log N / N → 0` (`ln_over_N_cv0`), and the algebra lemma `div_le_div`
  (`a/b ≤ c/d` from `a·d ≤ c·b`, `b, d > 0`).

  TRANSCRIPTION. `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`), `cv_infty u`
  is `Tendsto u atTop atTop` (`CoqReals.cv_infty_iff`), `INR N` is `(N : ℝ)`. Rocq `ln` agrees
  with `Real.log` on `(0, ∞)` and both are `0` at `0`; `/0 = 0` in both, so the `N = 0`
  terms agree too.

  MATHLIB IDENTIFICATIONS. `cv_infty_ln` is `Real.tendsto_log_atTop` composed with
  `tendsto_natCast_atTop_atTop`; `inv_sqrt_cv0` is `Real.tendsto_sqrt_atTop` and
  `tendsto_inv_atTop_zero`; `ln_over_N_cv0` is `Real.tendsto_pow_log_div_mul_add_atTop`
  (with `n = 1, a = 1, b = 0`); `div_le_div` is `div_le_div_iff₀`. Beyond Rocq:
  `ln_over_x_tendsto` gives the real-variable form `log x / x → 0` as `x → ∞`, and
  `ln_over_N_cv0_coq` the Rocq `Un_cv` form.

  FINDINGS. All true; none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace TDLean.Spectral.LnLimits

open Filter Topology

/-- ORACLE: spectral-theory/LnLimits.v : div_le_div. -/
theorem div_le_div (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d :=
  (div_le_div_iff₀ hb hd).2 h

/-- ORACLE: spectral-theory/LnLimits.v : cv_infty_ln. `log N → ∞`. -/
theorem cv_infty_ln : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- ORACLE: spectral-theory/LnLimits.v : inv_sqrt_cv0. `1/√N → 0`. -/
theorem inv_sqrt_cv0 : Tendsto (fun N : ℕ => (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- ORACLE: spectral-theory/LnLimits.v : inv_ln_cv0. `1/log N → 0`. -/
theorem inv_ln_cv0 : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp cv_infty_ln

/-- Beyond Rocq: the real-variable form, `log x / x → 0` as `x → ∞`. -/
theorem ln_over_x_tendsto : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- ORACLE: spectral-theory/LnLimits.v : ln_over_N_cv0. `log N / N → 0`. -/
theorem ln_over_N_cv0 : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
  ln_over_x_tendsto.comp tendsto_natCast_atTop_atTop

/-- `ln_over_N_cv0` in Rocq's `Un_cv` form. -/
theorem ln_over_N_cv0_coq : CoqReals.Un_cv (fun N : ℕ => Real.log N / N) 0 :=
  (CoqReals.Un_cv_iff _ _).2 ln_over_N_cv0

/-- The Rocq proof's squeeze: `0 ≤ log N / N ≤ 2/√N` for `N ≥ 1` (from `log x ≤ 2√x`). -/
theorem ln_over_N_le (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ Real.log N / N ∧ Real.log N / N ≤ 2 * (Real.sqrt N)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  refine ⟨div_nonneg (Real.log_natCast_nonneg N) hN0.le, ?_⟩
  rw [← div_eq_mul_inv]
  apply div_le_div _ _ _ _ hN0 hs
  nlinarith [ChebyshevPrime.ln_le_2sqrt N hN0]

end TDLean.Spectral.LnLimits
