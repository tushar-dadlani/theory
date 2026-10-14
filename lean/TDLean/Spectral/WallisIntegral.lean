/-
  TDLean.Spectral.WallisIntegral

  ORACLE: spectral-theory/WallisIntegral.v

  WHAT IS ACTUALLY PROVED. For `Wₙ = ∫₀^{π/2} sinⁿ x dx`:
  `W₀ = π/2`, `W₁ = 1`, `W_{n+2} = (n+1)/(n+2) · Wₙ`, `Wₙ ≥ 0`, together with the calculus
  lemmas behind the recurrence (`d/dx[sinⁿ⁺¹x cos x] = (n+1) sinⁿx − (n+2) sinⁿ⁺²x`).

  TRANSCRIPTION. `RiemannInt` over `[0, π/2]` ↦ `∫ x in 0..π/2`; `Riemann_integrable` ↦
  `IntervalIntegrable`; `derivable_pt_lim f x l` ↦ `HasDerivAt f l x`; `continuity` ↦
  `Continuous`. Coq's `C1_fun` records `mcos`, `H_C1` become plain functions together with
  their derivative lemmas (`mcos_deriv`, `H_deriv`) and `ContDiff ℝ 1` facts.

  MATHLIB IDENTIFICATIONS.
  * `Wallis_rec` is mathlib's general reduction formula `integral_sin_pow` on `[0, π/2]`.
  * `Wallis_eq_half_integral_zero_pi : Wₙ = ½ ∫₀^π sinⁿ` (mathlib works on `[0, π]`).
  * `W_eq_Wallis_ratio : (π/2)⁻¹ · Real.Wallis.W k = W_{2k+1} / W_{2k}`, connecting to mathlib's
    Wallis product `Real.Wallis.W` (hence to `Real.tendsto_prod_pi_div_two`).
  * Strict positivity `Wallis_pos` (Coq proves only `≥ 0`).

  FINDINGS. All statements correct as stated.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace TDLean.Spectral.WallisIntegral

open Real intervalIntegral

/-- ORACLE: spectral-theory/WallisIntegral.v : sin_pow. -/
noncomputable def sin_pow (n : ℕ) (x : ℝ) : ℝ := sin x ^ n

/-- ORACLE: spectral-theory/WallisIntegral.v : cont_sin_pow. -/
theorem cont_sin_pow (n : ℕ) : Continuous (sin_pow n) := by
  unfold sin_pow; fun_prop

/-- ORACLE: spectral-theory/WallisIntegral.v : sin_pow_RI. -/
theorem sin_pow_RI (n : ℕ) : IntervalIntegrable (sin_pow n) MeasureTheory.volume 0 (π / 2) :=
  (cont_sin_pow n).intervalIntegrable _ _

/-- ORACLE: spectral-theory/WallisIntegral.v : Wallis. -/
noncomputable def Wallis (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..π / 2, sin_pow n x

/-- ORACLE: spectral-theory/WallisIntegral.v : int_scal. (Continuity is not needed.) -/
theorem int_scal (f : ℝ → ℝ) (c : ℝ) (_hf : Continuous f) :
    ∫ x in (0 : ℝ)..π / 2, c * f x = c * ∫ x in (0 : ℝ)..π / 2, f x :=
  intervalIntegral.integral_const_mul c f

/-- ORACLE: spectral-theory/WallisIntegral.v : Wallis_0. -/
theorem Wallis_0 : Wallis 0 = π / 2 := by simp [Wallis, sin_pow]

/-- ORACLE: spectral-theory/WallisIntegral.v : mcos_deriv. -/
theorem mcos_deriv (x : ℝ) : HasDerivAt (fun y => -cos y) (sin x) x := by
  simpa using (hasDerivAt_cos x).neg

/-- ORACLE: spectral-theory/WallisIntegral.v : mcos. (A `C1_fun` in Coq.) -/
noncomputable def mcos (x : ℝ) : ℝ := -cos x

theorem mcos_contDiff : ContDiff ℝ 1 mcos := by unfold mcos; fun_prop

/-- ORACLE: spectral-theory/WallisIntegral.v : mcos_val. -/
theorem mcos_val (x : ℝ) : mcos x = -cos x := rfl

/-- ORACLE: spectral-theory/WallisIntegral.v : Wallis_1. -/
theorem Wallis_1 : Wallis 1 = 1 := by simp [Wallis, sin_pow]

/-- ORACLE: spectral-theory/WallisIntegral.v : Hval. -/
noncomputable def Hval (n : ℕ) (x : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * sin_pow n x - ((n + 2 : ℕ) : ℝ) * sin_pow (n + 2) x

/-- ORACLE: spectral-theory/WallisIntegral.v : sin_pow_deriv. (`pred k` is `k - 1`.) -/
theorem sin_pow_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => sin y ^ k) ((k : ℝ) * sin x ^ (k - 1) * cos x) x := by
  simpa using (hasDerivAt_sin x).pow k

/-- ORACLE: spectral-theory/WallisIntegral.v : H_deriv. -/
theorem H_deriv (n : ℕ) (x : ℝ) : HasDerivAt (fun y => sin y ^ (n + 1) * cos y) (Hval n x) x := by
  have h := (sin_pow_deriv (n + 1) x).mul (hasDerivAt_cos x)
  convert h using 1
  have hc : cos x ^ 2 = 1 - sin x ^ 2 := by rw [cos_sq']
  simp only [Hval, sin_pow, Nat.add_sub_cancel]
  push_cast
  linear_combination (-((n : ℝ) + 1) * sin x ^ n) * hc

/-- ORACLE: spectral-theory/WallisIntegral.v : Hval_cont. -/
theorem Hval_cont (n : ℕ) : Continuous (Hval n) := by
  unfold Hval; exact ((cont_sin_pow n).const_mul _).sub ((cont_sin_pow _).const_mul _)

/-- ORACLE: spectral-theory/WallisIntegral.v : H_C1. (A `C1_fun` in Coq.) -/
noncomputable def H_C1 (n : ℕ) (x : ℝ) : ℝ := sin x ^ (n + 1) * cos x

theorem H_C1_contDiff (n : ℕ) : ContDiff ℝ 1 (H_C1 n) := by unfold H_C1; fun_prop

/-- ORACLE: spectral-theory/WallisIntegral.v : H_C1_val. -/
theorem H_C1_val (n : ℕ) (x : ℝ) : H_C1 n x = sin x ^ (n + 1) * cos x := rfl

/-- ORACLE: spectral-theory/WallisIntegral.v : Wallis_rec. Here via mathlib's
  `integral_sin_pow`; a from-FTC proof through `H_deriv` is `Wallis_rec_ftc`. -/
theorem Wallis_rec (n : ℕ) :
    Wallis (n + 2) = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * Wallis n := by
  simp only [Wallis, sin_pow]
  rw [integral_sin_pow]
  simp

/-- The Coq route: FTC on `H_C1` gives `0 = (n+1) Wₙ − (n+2) W_{n+2}`. -/
theorem Wallis_rec_ftc (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Wallis n - ((n + 2 : ℕ) : ℝ) * Wallis (n + 2) = 0 := by
  have hftc := integral_eq_sub_of_hasDerivAt (a := 0) (b := π / 2)
    (fun x _ => H_deriv n x) ((Hval_cont n).intervalIntegrable _ _)
  simp only [sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero, mul_zero] at hftc
  rw [Wallis, Wallis, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub]
  · rw [show (fun x => ((n + 1 : ℕ) : ℝ) * sin_pow n x - ((n + 2 : ℕ) : ℝ) * sin_pow (n + 2) x)
      = Hval n from rfl, hftc]
    simp
  all_goals exact ((cont_sin_pow _).const_mul _).intervalIntegrable _ _

/-- ORACLE: spectral-theory/WallisIntegral.v : Wallis_nonneg. -/
theorem Wallis_nonneg (n : ℕ) : 0 ≤ Wallis n := by
  apply intervalIntegral.integral_nonneg (by positivity)
  intro x hx
  exact pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])) n

/-! ### Identifications with mathlib's `[0, π]` integrals and Wallis product -/

/-- `Wₙ = ½ ∫₀^π sinⁿ`. Both sides satisfy the same two-step recurrence and base cases. -/
theorem Wallis_eq_half_integral_zero_pi (n : ℕ) :
    Wallis n = (∫ x in (0 : ℝ)..π, sin x ^ n) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Wallis_0]; simp
  | one => rw [Wallis_1]; simp
  | more n ih _ =>
    rw [Wallis_rec, ih, integral_sin_pow]
    simp; ring

theorem Wallis_pos (n : ℕ) : 0 < Wallis n := by
  rw [Wallis_eq_half_integral_zero_pi]; exact half_pos (integral_sin_pow_pos n)

/-- Connection to mathlib's Wallis product `Real.Wallis.W`. -/
theorem W_eq_Wallis_ratio (k : ℕ) :
    (π / 2)⁻¹ * Real.Wallis.W k = Wallis (2 * k + 1) / Wallis (2 * k) := by
  rw [Real.Wallis.W_eq_integral_sin_pow_div_integral_sin_pow, Wallis_eq_half_integral_zero_pi,
    Wallis_eq_half_integral_zero_pi, div_div_div_cancel_right₀ two_ne_zero]

end TDLean.Spectral.WallisIntegral
