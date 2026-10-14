/-
  TDLean.Spectral.GaussPiValue

  ORACLE: spectral-theory/GaussPiValue.v

  WHAT IS PROVED. The normalised Gaussian `∫_ℝ e^{−πx²} = 1`, by scaling the full-line value
  `∫_ℝ e^{−x²} = √π` (`GaussFull.gauss_R`):
  * `RInt_scal_cont`: `∫_a^b c·f = c·∫_a^b f` (Rocq: `a ≤ b`, `f` continuous);
  * `exp_pi x = e^{−πx²}`, `cont_exp_pi`, `exp_pi_int` (integrable on every interval),
    `exp_sq_scale`: `e^{−(√π t)²} = e^{−πt²}`;
  * `gauss_scale`: `√π·∫_{−A}^A e^{−πt²} = ∫_{−√πA}^{√πA} e^{−u²}` (substitution `u = √π t`);
  * `cv_infty_scale`: `c > 0`, `a_k → ∞` ⇒ `c·a_k → ∞`;
  * `gauss_pi_seq`: `∫_{−√k}^{√k} e^{−πx²} → 1`; `gauss_pi : ImproperCvR exp_pi 1`.
  All 8 Rocq results and the definition `exp_pi` are ported.

  TRANSCRIPTION. As in `GaussFull`: `RiemannInt pr` is `∫ x in a..b` for every witness
  (`RiemannInt.RiemannInt_eq`), so results taking witnesses keep them; Rocq's
  `Riemann_integrable exp_pi a b` (all `a, b`) becomes `IntervalIntegrable` (the one-way
  bridge, as for `GaussValue.exp_sq_int`); `cv_infty`, `Un_cv` are the `CoqReals` predicates
  (`cv_infty_iff`, `Un_cv_iff`); `continuity f` is `Continuous f`. `PI` is `Real.pi`.

  MATHLIB IDENTIFICATIONS.
  * `gauss_scale` is `intervalIntegral.integral_comp_mul_left`.
  * `RInt_scal_cont` is `intervalIntegral.integral_const_mul`.
  * The value is mathlib's `integral_gaussian π` (`∫ x, e^{−πx²} = √(π/π) = 1`):
    `integral_exp_pi_eq_one`, and `gauss_pi_eq_integral` shows the symmetric improper limit is
    the Lebesgue integral over ℝ.

  FINDINGS. All true as stated. Unneeded hypotheses: `RInt_scal_cont` holds for every `f`, `c`,
  `a`, `b` (no continuity, no `a ≤ b`: `RInt_scal_integral`); `gauss_scale` holds for every real
  `A` (`gauss_scale_integral`). Rocq "no new axioms (classical Reals only)"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussFull
import TDLean.Spectral.LocalCoV

namespace TDLean.Spectral.GaussPiValue

open Real Filter Topology MeasureTheory TDLean.Spectral.CoqReals TDLean.Spectral.GaussValue
  TDLean.Spectral.GaussFull

/-! ## Scalars out of a Riemann integral -/

/-- `∫_a^b c·f = c·∫_a^b f` for every `f`, `c`, `a`, `b`. -/
theorem RInt_scal_integral (f : ℝ → ℝ) (c a b : ℝ) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x :=
  intervalIntegral.integral_const_mul c f

/-- ORACLE: spectral-theory/GaussPiValue.v : RInt_scal_cont.
(Continuity and `a ≤ b` are not needed: `RInt_scal_integral`.) -/
theorem RInt_scal_cont (f : ℝ → ℝ) (c a b : ℝ) (_hab : a ≤ b) (_hcont : Continuous f)
    (prf : RiemannInt.Riemann_integrable f a b)
    (prcf : RiemannInt.Riemann_integrable (fun x => c * f x) a b) :
    RiemannInt.RiemannInt prcf = c * RiemannInt.RiemannInt prf := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq, RInt_scal_integral]

/-! ## The normalised Gaussian -/

/-- ORACLE: spectral-theory/GaussPiValue.v : exp_pi. `x ↦ e^{−πx²}`. -/
noncomputable def exp_pi (x : ℝ) : ℝ := Real.exp (-(π * x ^ 2))

/-- ORACLE: spectral-theory/GaussPiValue.v : cont_exp_pi. -/
theorem cont_exp_pi (x : ℝ) : ContinuousAt exp_pi x := by unfold exp_pi; fun_prop

/-- ORACLE: spectral-theory/GaussPiValue.v : exp_pi_int.
(Rocq builds a `Riemann_integrable` witness; here mathlib's `IntervalIntegrable`.) -/
theorem exp_pi_int (a b : ℝ) : IntervalIntegrable exp_pi volume a b :=
  (continuous_iff_continuousAt.2 cont_exp_pi).intervalIntegrable a b

/-- ORACLE: spectral-theory/GaussPiValue.v : exp_sq_scale. -/
theorem exp_sq_scale (t : ℝ) : exp_sq (Real.sqrt π * t) = exp_pi t := by
  unfold exp_sq exp_pi
  rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]

/-! ## The scaling identity -/

/-- `√π·∫_{−A}^A e^{−πt²} = ∫_{−√πA}^{√πA} e^{−u²}` for every real `A`. -/
theorem gauss_scale_integral (A : ℝ) :
    Real.sqrt π * ∫ t in -A..A, exp_pi t =
      ∫ u in -(Real.sqrt π * A)..Real.sqrt π * A, exp_sq u := by
  have hs : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := intervalIntegral.integral_comp_mul_left (a := -A) (b := A) exp_sq hs
  simp only [exp_sq_scale] at h
  rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, mul_neg]

/-- ORACLE: spectral-theory/GaussPiValue.v : gauss_scale.
(`0 ≤ A` is not needed: `gauss_scale_integral`.) -/
theorem gauss_scale (A : ℝ) (_hA : 0 ≤ A)
    (prPi : RiemannInt.Riemann_integrable exp_pi (-A) A)
    (prSq : RiemannInt.Riemann_integrable exp_sq (-(Real.sqrt π * A)) (Real.sqrt π * A)) :
    Real.sqrt π * RiemannInt.RiemannInt prPi = RiemannInt.RiemannInt prSq := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq, gauss_scale_integral]

/-! ## The value -/

/-- ORACLE: spectral-theory/GaussPiValue.v : cv_infty_scale. -/
theorem cv_infty_scale (c : ℝ) (hc : 0 < c) (a : ℕ → ℝ) (ha : cv_infty a) :
    cv_infty (fun k => c * a k) := by
  rw [cv_infty_iff] at ha ⊢
  exact ha.const_mul_atTop hc

/-- `∫_{−√k}^{√k} e^{−πx²} → 1`, over interval integrals. -/
theorem gauss_pi_seq_integral :
    Tendsto (fun k : ℕ => ∫ x in -Real.sqrt k..Real.sqrt k, exp_pi x) atTop (𝓝 1) := by
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hb : Tendsto (fun k : ℕ => Real.sqrt π * Real.sqrt k) atTop atTop :=
    cv_infty_sqrt.const_mul_atTop hsp
  have h := (gauss_R_tendsto.comp hb).const_mul (Real.sqrt π)⁻¹
  rw [inv_mul_cancel₀ hsp.ne'] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [← gauss_scale_integral, ← mul_assoc, inv_mul_cancel₀ hsp.ne', one_mul]

/-- ORACLE: spectral-theory/GaussPiValue.v : gauss_pi_seq. -/
theorem gauss_pi_seq
    (pr : ∀ k : ℕ, RiemannInt.Riemann_integrable exp_pi (-Real.sqrt k) (Real.sqrt k)) :
    Un_cv (fun k => RiemannInt.RiemannInt (pr k)) 1 := by
  rw [Un_cv_iff]
  simp only [RiemannInt.RiemannInt_eq]
  exact gauss_pi_seq_integral

/-- ORACLE: spectral-theory/GaussPiValue.v : gauss_pi. `∫_ℝ e^{−πx²} = 1` as a symmetric
improper integral. -/
theorem gauss_pi : ImproperCvR exp_pi 1 :=
  improperR_welldef exp_pi exp_pi_int (fun _ => (Real.exp_pos _).le) (fun k => Real.sqrt k) _
    (fun _ => Real.sqrt_nonneg _) ((cv_infty_iff _).2 cv_infty_sqrt)
    ((Un_cv_iff _ _).2 gauss_pi_seq_integral)

/-- `gauss_pi` with the literal Rocq definition, for every witness family. -/
theorem gauss_pi_coq (Hint : ∀ a b, RiemannInt.Riemann_integrable exp_pi a b) :
    ImproperCvR_coq exp_pi Hint 1 :=
  (ImproperCvR_coq_iff _ _ _).2 gauss_pi

/-- `gauss_pi` in mathlib's language. -/
theorem gauss_pi_tendsto : Tendsto (fun A => ∫ x in -A..A, exp_pi x) atTop (𝓝 1) :=
  (ImproperCvR_iff _ _).1 gauss_pi

/-- Graph edge: mathlib's `integral_gaussian π`, `∫ x, e^{−πx²} = 1`. -/
theorem integral_exp_pi_eq_one : ∫ x : ℝ, exp_pi x = 1 := by
  have h := integral_gaussian π
  rw [div_self Real.pi_pos.ne', Real.sqrt_one] at h
  simpa only [exp_pi, neg_mul] using h

/-- Graph edge: the symmetric improper limit is the Lebesgue integral over ℝ. -/
theorem gauss_pi_eq_integral :
    Tendsto (fun A => ∫ x in -A..A, exp_pi x) atTop (𝓝 (∫ x : ℝ, exp_pi x)) := by
  rw [integral_exp_pi_eq_one]; exact gauss_pi_tendsto

end TDLean.Spectral.GaussPiValue
