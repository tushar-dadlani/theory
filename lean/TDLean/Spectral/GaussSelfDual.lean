/-
  TDLean.Spectral.GaussSelfDual

  ORACLE: spectral-theory/GaussSelfDual.v

  WHAT IS PROVED ("Leibniz-gap Phases 4 & 5"). The Gaussian cosine transform
  `F(ξ) = ∫_ℝ e^{−πx²} cos(2πxξ) dx` (`GaussTransform.F_transform`) equals `e^{−πξ²}`
  (`fourier_self_dual`), along the Rocq route: integration by parts on `[−k, k]` with
  `P(x) = e^{−πx²} sin(2πxξ)` (`ibp_identity`: `S_deriv ξ k + 2πξ·S_transform ξ k =
  2e^{−πk²} sin(2πkξ)`), `e^{−πk²} → 0` (`exp_pi_cv0`), hence the ODE `g(ξ) = −2πξ·F(ξ)`
  (`fourier_ode`, `g = GaussDerivValue.g_deriv`); with `F' = g` (`GaussLeibnizCVU.fourier_deriv`)
  and `F(0) = 1` (`F_transform_0`, via `S_transform_0`), `GaussFourier.gaussian_ode_unique`
  gives the value. Helpers: derivatives of `c·z`, `2πzb`, `sin(2πzb)` (`dscal`, `dlin2`,
  `dsin_lin`). All 9 Rocq results are ported.

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt`, `Un_cv` is `CoqReals.Un_cv`
  (`CoqReals.derivable_pt_lim_iff`, `Un_cv_iff`); `INR k` is `(k : ℝ)`; `RiemannInt` of the
  Rocq witnesses is the interval integral (`RiemannInt.RiemannInt_eq`, `S_deriv_eq`).

  MATHLIB IDENTIFICATIONS. `fourier_self_dual` is mathlib's statement that the Gaussian is its
  own Fourier transform, `𝓕 (x ↦ e^{−πx²}) = (ξ ↦ e^{−πξ²})` (wave 8's
  `GaussFourier.fourier_exp_pi`, from `fourierIntegral_gaussian_pi`), in cosine form; it was
  already proved for the same `F_transform` in wave 9 (`GaussTransform.F_transform_eq`), and
  `fourier_self_dual_eq_F_transform_eq` records that the two routes agree.
  `fourier_ode` is `GaussDerivValue.g_deriv_eq` (`g(ξ) = −2πξ e^{−πξ²}`) rearranged.
  `exp_pi_cv0` is `GaussDeriv.tendsto_exp_pi_atTop` along `ℕ`.

  FINDINGS. All true as stated; nothing vacuous. The Rocq header's "Leibniz gap is now
  CLOSED" is accurate for Rocq; in Lean the value was available from mathlib since wave 8.
  Rocq "no new axioms (classical Reals)"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussLeibnizCVU
import TDLean.Spectral.GaussTransform
import TDLean.Spectral.GaussDerivValue
import TDLean.Spectral.GaussFourier
import TDLean.Spectral.GaussDeriv

namespace TDLean.Spectral.GaussSelfDual

open Real Filter Topology MeasureTheory TDLean.Spectral.GaussPiValue
open TDLean.Spectral.GaussTransform (fcos S_transform Dseq D_cv' F_transform F_transform_cv
  cont_fcos)
open TDLean.Spectral.GaussDerivValue (fsin S_deriv S_deriv_eq g_deriv g_deriv_cv cont_fsin
  exp_pi_even)

/-! ## Derivative helpers -/

/-- ORACLE: spectral-theory/GaussSelfDual.v : dscal. -/
theorem dscal (c x : ℝ) : HasDerivAt (fun z => c * z) c x := by
  simpa using (hasDerivAt_id x).const_mul c

/-- ORACLE: spectral-theory/GaussSelfDual.v : dlin2. -/
theorem dlin2 (b x : ℝ) : HasDerivAt (fun z => 2 * π * z * b) (2 * π * b) x := by
  simpa using ((hasDerivAt_id x).const_mul (2 * π)).mul_const b

/-- ORACLE: spectral-theory/GaussSelfDual.v : dsin_lin. -/
theorem dsin_lin (b x : ℝ) :
    HasDerivAt (fun z => Real.sin (2 * π * z * b)) (Real.cos (2 * π * x * b) * (2 * π * b)) x :=
  (Real.hasDerivAt_sin _).comp x (dlin2 b x)

/-! ## `e^{−πk²} → 0` -/

/-- ORACLE: spectral-theory/GaussSelfDual.v : exp_pi_cv0. -/
theorem exp_pi_cv0 : CoqReals.Un_cv (fun k : ℕ => exp_pi k) 0 := by
  rw [CoqReals.Un_cv_iff]
  exact GaussDeriv.tendsto_exp_pi_atTop.comp tendsto_natCast_atTop_atTop

/-! ## Integration by parts on `[−k, k]` -/

/-- ORACLE: spectral-theory/GaussSelfDual.v : ibp_identity. -/
theorem ibp_identity (xi : ℝ) (k : ℕ) :
    S_deriv xi k + 2 * π * xi * S_transform xi k =
      2 * exp_pi k * Real.sin (2 * π * k * xi) := by
  set P : ℝ → ℝ := fun x => exp_pi x * Real.sin (2 * π * x * xi)
  have dP : ∀ x, HasDerivAt P (fsin xi x + 2 * π * xi * fcos xi x) x := by
    intro x
    have h := (GaussDerivValue.dexp_pi' x).mul (dsin_lin xi x)
    convert h using 1
    simp only [fsin, fcos]; ring
  have hint : IntervalIntegrable (fun x => fsin xi x + 2 * π * xi * fcos xi x) volume
      (-(k : ℝ)) k :=
    ((cont_fsin xi).add (continuous_const.mul (cont_fcos xi))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dP x) hint
  rw [intervalIntegral.integral_add (f := fsin xi) (g := fun x => 2 * π * xi * fcos xi x)
    ((cont_fsin xi).intervalIntegrable _ _)
    ((continuous_const.mul (cont_fcos xi)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  rw [S_deriv_eq, S_transform, hftc]
  simp only [P, exp_pi_even]
  rw [show 2 * π * -(k : ℝ) * xi = -(2 * π * k * xi) by ring, Real.sin_neg]
  ring

/-! ## The ODE `g = −2πξ·F` -/

/-- ORACLE: spectral-theory/GaussSelfDual.v : fourier_ode. -/
theorem fourier_ode (xi : ℝ) : g_deriv xi = -(2 * π * xi) * F_transform xi := by
  have hbd : Tendsto (fun k : ℕ => 2 * exp_pi k * Real.sin (2 * π * k * xi)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => 2 * exp_pi k) atTop (𝓝 0) := by
      simpa using ((CoqReals.Un_cv_iff _ _).1 exp_pi_cv0).const_mul 2
    refine squeeze_zero_norm (fun k => ?_) h2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by have := Real.exp_pos (-(π * (k : ℝ) ^ 2)); unfold exp_pi; positivity)]
    exact mul_le_of_le_one_right (by unfold exp_pi; positivity) (Real.abs_sin_le_one _)
  have hS := (CoqReals.Un_cv_iff _ _).1 (F_transform_cv xi)
  have hlim : Tendsto (S_deriv xi) atTop (𝓝 (0 - 2 * π * xi * F_transform xi)) := by
    have := hbd.sub (hS.const_mul (2 * π * xi))
    refine this.congr fun k => ?_
    have := ibp_identity xi k
    linarith
  rw [tendsto_nhds_unique (g_deriv_cv xi) hlim]; ring

/-! ## `F(0) = 1` and the self-duality -/

/-- ORACLE: spectral-theory/GaussSelfDual.v : S_transform_0. -/
theorem S_transform_0 (k : ℕ) : S_transform 0 k = Dseq k := by
  simp [S_transform, Dseq, fcos]

/-- ORACLE: spectral-theory/GaussSelfDual.v : F_transform_0. -/
theorem F_transform_0 : F_transform 0 = 1 := by
  have h1 := (CoqReals.Un_cv_iff _ _).1 (F_transform_cv 0)
  have h2 := (CoqReals.Un_cv_iff _ _).1 D_cv'
  rw [show S_transform 0 = Dseq from funext S_transform_0] at h1
  exact tendsto_nhds_unique h1 h2

/-- ORACLE: spectral-theory/GaussSelfDual.v : fourier_self_dual.
**`∫_ℝ e^{−πx²} cos(2πxξ) dx = e^{−πξ²}`**, along the Rocq route (ODE uniqueness). -/
theorem fourier_self_dual (xi : ℝ) : F_transform xi = Real.exp (-(π * xi ^ 2)) :=
  GaussFourier.gaussian_ode_unique F_transform
    (fun x => by rw [← fourier_ode]; exact GaussLeibnizCVU.fourier_deriv x) F_transform_0 xi

/-- The Rocq route agrees with wave 9's `GaussTransform.F_transform_eq` (from mathlib's
Gaussian Fourier transform). -/
theorem fourier_self_dual_eq_F_transform_eq (xi : ℝ) :
    fourier_self_dual xi = GaussTransform.F_transform_eq xi := rfl

/-- The mathlib form: the Gaussian `e^{−πx²}` is its own Fourier transform. -/
theorem fourier_self_dual_mathlib :
    (FourierTransform.fourier fun x : ℝ => (exp_pi x : ℂ)) = fun ξ => (exp_pi ξ : ℂ) :=
  GaussFourier.fourier_exp_pi

end TDLean.Spectral.GaussSelfDual
