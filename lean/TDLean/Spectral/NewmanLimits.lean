/-
  TDLean.Spectral.NewmanLimits

  ORACLE: spectral-theory/NewmanLimits.v

  WHAT IS PROVED. Both Rocq results, two elementary limits along integer sequences:
  * `exp_decay_T_cv0`: `C e^{−δn} → 0` for `δ > 0`;
  * `bound_over_R_cv0`: `C/(n+1) → 0`.
  Real-parameter forms (`T, R → ∞` over `ℝ`): `exp_decay_T_tendsto`, `bound_over_R_tendsto`.

  TRANSCRIPTION. `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`), `INR (S n)` is
  `((n + 1 : ℕ) : ℝ)`. Rocq's proofs reuse `LaplaceFull.exp_neg_cv0`, `cv_infty_scal_pos`,
  `Un_cv_cscal_R`, `PerronSeriesInt.Un_cv_shift`, `GammaFunction.Un_cv_C_over_N`; so do these.

  NEWMAN / PNT IDENTIFICATIONS (beyond Rocq). The Rocq header describes these as the limits
  that drive Newman's triple limit (`R` fixed, `δ → 0`, `T → ∞`, then `R → ∞`) and says
  "what remains is Cauchy's formula on the contour and `g`'s analytic continuation". Both are
  done in the repository: `newman_tauberian_link` restates `TDLean.Newman.newman_tauberian`
  (contour identity + ML estimates + the limits), and `newman_conclusion` is
  `TDLean.PNT.tendsto_integral_fNewman'`: `∫_0^T (ψ(eᵗ)e^{−t} − 1) dt → g(0)`, the analytic
  input of the prime number theorem.

  FINDINGS. Both true, not vacuous; nothing here is specific to Newman (they are standard
  limits). In `exp_decay_T_cv0` the hypothesis `0 < δ` is needed (for `δ ≤ 0`, `C ≠ 0` the
  sequence does not tend to `0`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LaplaceFull
import TDLean.Spectral.PerronSeriesInt
import TDLean.Spectral.GammaFunction
import TDLean.PNT.Tauberian

namespace TDLean.Spectral.NewmanLimits

open Filter Topology Set TDLean.Spectral.LaplaceFull

/-- ORACLE: spectral-theory/NewmanLimits.v : exp_decay_T_cv0.
`C e^{−δn} → 0` as `n → ∞`, for `δ > 0`. -/
theorem exp_decay_T_cv0 (delta C : ℝ) (Hd : 0 < delta) :
    Tendsto (fun n : ℕ => C * Real.exp (-(delta * n))) atTop (𝓝 0) := by
  have h := Un_cv_cscal_R _ 0 C (exp_neg_cv0 _ (cv_infty_scal_pos delta Hd _ cv_infty_INR_loc))
  simpa using h

/-- ORACLE: spectral-theory/NewmanLimits.v : bound_over_R_cv0. `C/(n+1) → 0`. -/
theorem bound_over_R_cv0 (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  (PerronSeriesInt.Un_cv_shift (fun N : ℕ => C / N) 0 1
    (GammaFunction.Un_cv_C_over_N C)).congr fun n => by rw [add_comm]

/-- Real-parameter form: `C e^{−δT} → 0` as `T → ∞` over `ℝ` (`δ > 0`). -/
theorem exp_decay_T_tendsto (delta C : ℝ) (Hd : 0 < delta) :
    Tendsto (fun T : ℝ => C * Real.exp (-(delta * T))) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop Hd)).const_mul C
  simpa [Function.comp_def] using h

/-- Real-parameter form: `C/R → 0` as `R → ∞` over `ℝ`. -/
theorem bound_over_R_tendsto (C : ℝ) : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- `0 < δ` is needed in `exp_decay_T_cv0`: at `δ = 0`, `C = 1` the sequence is constant `1`. -/
theorem exp_decay_T_cv0_needs_pos :
    ¬ Tendsto (fun n : ℕ => (1 : ℝ) * Real.exp (-(0 * n))) atTop (𝓝 0) := by
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- The limit argument these atoms feed, done: **Newman's Tauberian theorem**
(`TDLean.Newman.newman_tauberian`). If `‖f‖ ≤ B` on `[0, ∞)`, `g` is the Laplace transform
of `f` on `Re z > 0` and extends holomorphically past the axis, then `∫_0^T f → g(0)`. -/
theorem newman_tauberian_link {f : ℝ → ℂ} {g : ℂ → ℂ} {B : ℝ}
    (hfi : ∀ T : ℝ, IntervalIntegrable f MeasureTheory.volume 0 T)
    (hB : ∀ t, 0 ≤ t → ‖f t‖ ≤ B)
    (hint : ∀ z : ℂ, 0 < z.re →
      MeasureTheory.IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Ioi 0))
    (hgL : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)))
    (hregion : ∀ R : ℝ, 0 < R → ∃ α U, Real.pi / 2 < α ∧ α ≤ Real.pi ∧ IsOpen U ∧
      TDLean.Newman.StarAboutZero U ∧ (0 : ℂ) ∈ U ∧ TDLean.Newman.contourSet R α ⊆ U ∧
      DifferentiableOn ℂ g U) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  refine (TDLean.Newman.newman_tauberian hfi hB hint hgL hregion).congr fun T => ?_
  rw [TDLean.Newman.gT]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp

/-- **Newman's conclusion for the PNT** (`TDLean.PNT.tendsto_integral_fNewman'`):
`∫_0^T (ψ(eᵗ)e^{−t} − 1) dt → g(0)` as `T → ∞`. -/
theorem newman_conclusion :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, TDLean.PNT.fNewmanC t) atTop
      (𝓝 (TDLean.PNT.gNewman 0)) :=
  TDLean.PNT.tendsto_integral_fNewman'

end TDLean.Spectral.NewmanLimits
