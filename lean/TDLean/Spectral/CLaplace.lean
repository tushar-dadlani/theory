/-
  TDLean.Spectral.CLaplace

  ORACLE: spectral-theory/CLaplace.v

  WHAT THE ROCQ FILE PROVES. For `f : ℝ → ℂ` continuous, `0 ≤ T`, and `‖f‖ ≤ B` on `[0,T]`,
  the truncated Laplace transform `g_T(z) = ∫₀ᵀ f(t) e^{−zt} dt` has complex derivative
  `g_T'(z) = ∫₀ᵀ f(t)(−t) e^{−zt} dt` at every `z` (`gT_holo`). The proof is a direct
  ε-δ estimate: `e^{−(z+h)t} = e^{−zt}e^{−ht}` (`cexpzt_add`), the increment integrand is
  `f(t) e^{−zt} (e^u − 1 − u)` with `u = −ht` (`lint_increment`), bounded pointwise by
  `‖f t‖ e^{−Re z·t}·3(‖h‖t)²e^{‖h‖t}` (`lint_increment_mod`), then the ML estimate. Helpers:
  `exp_le_compat`, `negRtoC_cont`, `lint_cont`, `ldint_cont`.

  EXISTING COVERAGE. `gT_holo` was already ported as brick C7, `TDLean.Newman.Laplace`
  (`Newman.hasDerivAt_gT`, `Newman.differentiable_gT`), by differentiation under the
  integral sign (mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`) for merely
  interval-integrable bounded `f`. This module ports the remaining lemmas and links:
  `g_T`/`g_T'` (Rocq's `Cintf` of `lint`/`ldint`) are `Newman.gT`/`Newman.gT'`
  (`g_T_eq`, `g_T'_eq`), and `gT_holo` is `Newman.hasDerivAt_gT`.

  MATHLIB IDENTIFICATIONS. `cexpzt z t = exp (z t)` (`CExpKernel`), `Cintf = ∫ x in a..b`
  (`CIntegral2.Cintf_eq`), `is_Cderiv = HasDerivAt`, `Cexpf_remainder` is
  `CexpRemainder.Cexpf_remainder`.

  FINDINGS. All true as stated. In `gT_holo` the hypotheses `0 ≤ T` and the explicit bound
  are not needed for continuous `f` (continuity on the compact `[0,T]` bounds it; `T < 0`
  is covered by `uIcc`): `gT_holo_of_continuous`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Newman.Laplace
import TDLean.Spectral.CExpKernel
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.CIntegral2

namespace TDLean.Spectral.CLaplace

open Complex Set
open TDLean.Spectral.CExpKernel (cexpzt)

/-- ORACLE: spectral-theory/CLaplace.v : exp_le_compat. -/
theorem exp_le_compat (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/CLaplace.v : negRtoC_cont. -/
theorem negRtoC_cont : Continuous fun t : ℝ => -(t : ℂ) := by fun_prop

variable (f : ℝ → ℂ)

/-- Transcription of `lint`: the integrand `f(t) e^{−zt}`. -/
noncomputable def lint (z : ℂ) (t : ℝ) : ℂ := f t * cexpzt (-z) t

/-- Transcription of `ldint`: the derivative integrand `f(t)(−t) e^{−zt}`. -/
noncomputable def ldint (z : ℂ) (t : ℝ) : ℂ := f t * (-(t : ℂ) * cexpzt (-z) t)

/-- ORACLE: spectral-theory/CLaplace.v : lint_cont. -/
theorem lint_cont (hf : Continuous f) (z : ℂ) : Continuous (lint f z) :=
  hf.mul (CExpKernel.Ccont_cexpzt _)

/-- ORACLE: spectral-theory/CLaplace.v : ldint_cont. -/
theorem ldint_cont (hf : Continuous f) (z : ℂ) : Continuous (ldint f z) :=
  hf.mul (negRtoC_cont.mul (CExpKernel.Ccont_cexpzt _))

/-- Transcription of `g_T` (Rocq: `Cintf (lint z) 0 T`). -/
noncomputable def g_T (T : ℝ) (z : ℂ) : ℂ := CIntegral2.Cintf (lint f z) 0 T

/-- Transcription of `g_T'`. -/
noncomputable def g_T' (T : ℝ) (z : ℂ) : ℂ := CIntegral2.Cintf (ldint f z) 0 T

/-- Bridge: `g_T` is the repository's `Newman.gT`. -/
theorem g_T_eq (hf : Continuous f) (T : ℝ) : g_T f T = Newman.gT f T := by
  funext z
  rw [g_T, CIntegral2.Cintf_eq ((CIntegral2.Ccont_iff _).2 (lint_cont f hf z)), Newman.gT]
  simp only [lint, cexpzt]

/-- Bridge: `g_T'` is the repository's `Newman.gT'`. -/
theorem g_T'_eq (hf : Continuous f) (T : ℝ) : g_T' f T = Newman.gT' f T := by
  funext z
  rw [g_T', CIntegral2.Cintf_eq ((CIntegral2.Ccont_iff _).2 (ldint_cont f hf z)), Newman.gT']
  simp only [ldint, cexpzt]

/-- ORACLE: spectral-theory/CLaplace.v : cexpzt_add. `e^{−(z+h)t} = e^{−zt}·e^{−ht}`. -/
theorem cexpzt_add (z h : ℂ) (t : ℝ) :
    cexpzt (-(z + h)) t = cexpzt (-z) t * Complex.exp (-h * t) := by
  rw [cexpzt, cexpzt, ← Complex.exp_add]; ring_nf

/-- ORACLE: spectral-theory/CLaplace.v : lint_increment. -/
theorem lint_increment (z h : ℂ) (t : ℝ) :
    lint f (z + h) t - lint f z t - h * ldint f z t
      = f t * (cexpzt (-z) t * (Complex.exp (-h * t) - 1 - -h * t)) := by
  simp only [lint, ldint, cexpzt_add]; ring

/-- ORACLE: spectral-theory/CLaplace.v : lint_increment_mod. -/
theorem lint_increment_mod (z h : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ‖lint f (z + h) t - lint f z t - h * ldint f z t‖
      ≤ ‖f t‖ * Real.exp (-z.re * t) * (3 * (‖h‖ * t) ^ 2 * Real.exp (‖h‖ * t)) := by
  rw [lint_increment, norm_mul, norm_mul, CExpKernel.Cmod_cexpzt, neg_re]
  have hu : ‖-h * (t : ℂ)‖ = ‖h‖ * t := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht]
  have := CexpRemainder.Cexpf_remainder (-h * t)
  rw [hu] at this
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- ORACLE: spectral-theory/CLaplace.v : gT_holo. `g_T` has complex derivative `g_T'` at
every `z` (via the brick `Newman.hasDerivAt_gT`). -/
theorem gT_holo (hf : Continuous f) (T : ℝ) (_hT : 0 ≤ T)
    (hfb : ∃ B, ∀ t, 0 ≤ t ∧ t ≤ T → ‖f t‖ ≤ B) (z : ℂ) :
    HasDerivAt (g_T f T) (g_T' f T z) z := by
  obtain ⟨B, hB⟩ := hfb
  rw [g_T_eq f hf, g_T'_eq f hf]
  refine Newman.hasDerivAt_gT (M := B) (hf.intervalIntegrable 0 T) (fun t ht => hB t ?_) z
  rw [uIcc_of_le _hT] at ht; exact ht

/-- `gT_holo` without the bound or the sign of `T`: continuity alone suffices. -/
theorem gT_holo_of_continuous (hf : Continuous f) (T : ℝ) (z : ℂ) :
    HasDerivAt (g_T f T) (g_T' f T z) z := by
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hf.norm.continuousOn
  rw [g_T_eq f hf, g_T'_eq f hf]
  exact Newman.hasDerivAt_gT (M := B) (hf.intervalIntegrable 0 T)
    (fun t ht => by simpa using hB t ht) z

/-- `g_T` is entire. -/
theorem gT_differentiable (hf : Continuous f) (T : ℝ) : Differentiable ℂ (g_T f T) :=
  fun z => (gT_holo_of_continuous f hf T z).differentiableAt

end TDLean.Spectral.CLaplace
