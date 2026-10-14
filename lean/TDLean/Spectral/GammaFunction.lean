/-
  TDLean.Spectral.GammaFunction

  ORACLE: spectral-theory/GammaFunction.v

  WHAT IS PROVED. The factorial integral `∫₀^∞ tⁿ e^{-t} dt = n!`, via the explicit
  antiderivative `Aanti n` of `gam n t = tⁿ e^{-t}`,
  `Aanti 0 t = -e^{-t}`, `Aanti (m+1) t = -t^{m+1} e^{-t} + (m+1) · Aanti m t`:
  * `Aanti_deriv`: `Aanti n` has derivative `gam n` everywhere; `Aanti_0`: `Aanti n 0 = -n!`;
  * `Aanti_lim0`: `Aanti n N → 0` along `N : ℕ` (and `Aanti_tendsto_atTop` along real `t`);
  * `newton_val`: `∫ t in 0..A, gam n t = Aanti n A - Aanti n 0`;
  * `gamma_n_eq_factorial`: `∫ t in 0..N, gam n t → n!` as `N → ∞` (`N : ℕ`);
  * plus the elementary growth toolkit of the Coq file (`exp_lb`, `poly_exp_cv0`, ...).

  IDENTIFICATIONS WITH MATHLIB.
  * The improper integral itself: `integral_Ioi_gam : ∫ t in Ioi 0, gam n t = n!`, proved
    from the antiderivative (via `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg`), i.e.
    independently of mathlib's Gamma API.
  * `gam_integral_eq_Gamma : ∫ t in Ioi 0, gam n t = Real.Gamma (n + 1)` (via
    `Real.Gamma_eq_integral`), hence `Gamma_nat_eq_factorial'` re-derives mathlib's
    `Real.Gamma_nat_eq_factorial` along an independent route.
  * Limit lemmas `Un_cv_*` are `Filter.Tendsto … atTop (𝓝 …)` facts (`tendsto_const_nhds`,
    `Tendsto.neg`, squeeze); `poly_exp_cv0` is `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`
    restricted to `ℕ`; `gamma_recurrence` is `Nat.factorial_succ` cast to `ℝ` (it is the
    "integer shadow" of `Real.Gamma_add_one`).

  FINDINGS. All 20 Coq results are true. The Coq `gam_newton` (a `Defined` lemma producing a
  Newton-integrability witness) is rendered as "`Aanti n` is an antiderivative of `gam n` on
  `[0, A]`, and `gam n` is interval-integrable there". The Coq theorem only takes the limit of
  integrals over `[0, N]` with `N : ℕ` — it never forms an improper integral; the honest
  improper statement `integral_Ioi_gam` is added here. `pow_div`'s hypothesis `b ≠ 0` is
  unnecessary in a field with `0⁻¹ = 0` (`div_pow`).
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecificLimits.Basic

namespace TDLean.Spectral.GammaFunction

open Real Filter Topology MeasureTheory Set
open scoped Nat

/-- ORACLE: spectral-theory/GammaFunction.v : exp_neg_deriv. -/
theorem exp_neg_deriv (t : ℝ) : HasDerivAt (fun x => exp (-x)) (-exp (-t)) t := by
  simpa using (hasDerivAt_neg t).exp

/-- ORACLE: spectral-theory/GammaFunction.v : Aanti (the recursive antiderivative). -/
noncomputable def Aanti : ℕ → ℝ → ℝ
  | 0, t => -exp (-t)
  | m + 1, t => -(t ^ (m + 1) * exp (-t)) + ((m + 1 : ℕ) : ℝ) * Aanti m t

/-- ORACLE: spectral-theory/GammaFunction.v : Aanti_deriv.
`d/dt Aanti n t = tⁿ e^{-t}`. -/
theorem Aanti_deriv (n : ℕ) (t : ℝ) : HasDerivAt (Aanti n) (t ^ n * exp (-t)) t := by
  induction n generalizing t with
  | zero =>
    have := (exp_neg_deriv t).neg
    simp only [neg_neg] at this
    simpa [Aanti] using this
  | succ m ih =>
    have h1 : HasDerivAt (fun x => x ^ (m + 1) * exp (-x))
        (((m + 1 : ℕ) : ℝ) * t ^ m * exp (-t) + t ^ (m + 1) * (-exp (-t))) t := by
      have := (hasDerivAt_pow (m + 1) t).mul (exp_neg_deriv t)
      simpa using this
    have h2 := h1.neg.add ((ih t).const_mul (((m + 1 : ℕ) : ℝ)))
    have hf : ((-fun x => x ^ (m + 1) * exp (-x)) + fun y => ((m + 1 : ℕ) : ℝ) * Aanti m y)
        = Aanti (m + 1) := by
      funext x; simp [Aanti]
    rw [hf] at h2
    convert h2 using 1
    push_cast; ring

/-- ORACLE: spectral-theory/GammaFunction.v : Aanti_0.
`Aanti n 0 = -n!`. -/
theorem Aanti_0 (n : ℕ) : Aanti n 0 = -(n ! : ℝ) := by
  induction n with
  | zero => simp [Aanti]
  | succ m ih =>
    simp only [Aanti, ih, Nat.factorial_succ]
    push_cast
    ring

/-! ### Limit toolkit (the Coq `Un_cv` lemmas as `Tendsto` facts) -/

/-- ORACLE: spectral-theory/GammaFunction.v : Un_cv_ext. -/
theorem Un_cv_ext (u v : ℕ → ℝ) (L : ℝ) (he : ∀ n, u n = v n)
    (hu : Tendsto u atTop (𝓝 L)) : Tendsto v atTop (𝓝 L) := by
  rwa [show v = u from funext fun n => (he n).symm]

/-- ORACLE: spectral-theory/GammaFunction.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/GammaFunction.v : Un_cv_opp. -/
theorem Un_cv_opp (u : ℕ → ℝ) (L : ℝ) (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => -u n) atTop (𝓝 (-L)) := hu.neg

/-- ORACLE: spectral-theory/GammaFunction.v : Un_cv_squeeze0. -/
theorem Un_cv_squeeze0 (a b : ℕ → ℝ) (hbnd : ∃ N0, ∀ n, N0 ≤ n → 0 ≤ a n ∧ a n ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨N0, h⟩ := hbnd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_ge_atTop N0] with n hn using (h n hn).1
  · filter_upwards [eventually_ge_atTop N0] with n hn using (h n hn).2

/-! ### Growth -/

/-- ORACLE: spectral-theory/GammaFunction.v : exp_nat_pow. -/
theorem exp_nat_pow (n : ℕ) (y : ℝ) : exp (n * y) = (exp y) ^ n := Real.exp_nat_mul y n

/-- ORACLE: spectral-theory/GammaFunction.v : exp_ge_id. -/
theorem exp_ge_id (z : ℝ) (_hz : 0 ≤ z) : z ≤ exp z := by
  linarith [Real.add_one_le_exp z]

/-- ORACLE: spectral-theory/GammaFunction.v : exp_lb.
`(x/(k+1))^(k+1) ≤ exp x` for `x ≥ 0`. -/
theorem exp_lb (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (x / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≤ exp x := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hz : 0 ≤ x / ((k + 1 : ℕ) : ℝ) := div_nonneg hx hk.le
  calc (x / ((k + 1 : ℕ) : ℝ)) ^ (k + 1)
      ≤ (exp (x / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) :=
        pow_le_pow_left₀ hz (exp_ge_id _ hz) _
    _ = exp x := by
        rw [← exp_nat_pow]; congr 1; field_simp

/-- ORACLE: spectral-theory/GammaFunction.v : Un_cv_C_over_N. -/
theorem Un_cv_C_over_N (C : ℝ) : Tendsto (fun N : ℕ => C / N) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat C

/-- ORACLE: spectral-theory/GammaFunction.v : pow_div.
(The hypothesis `b ≠ 0` is not needed: this is `div_pow`.) -/
theorem pow_div (a b : ℝ) (n : ℕ) (_hb : b ≠ 0) : (a / b) ^ n = a ^ n / b ^ n := div_pow a b n

/-- ORACLE: spectral-theory/GammaFunction.v : exp_lb2. -/
theorem exp_lb2 (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤ exp x := by
  rw [← div_pow]; exact exp_lb k x hx

/-- ORACLE: spectral-theory/GammaFunction.v : poly_exp_cv0.
`N^k e^{-N} → 0` along `N : ℕ`. -/
theorem poly_exp_cv0 (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ k * exp (-(N : ℝ))) atTop (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_natCast_atTop_atTop

/-- `Aanti n t → 0` as real `t → ∞`. -/
theorem Aanti_tendsto_atTop (n : ℕ) : Tendsto (Aanti n) atTop (𝓝 0) := by
  induction n with
  | zero =>
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).neg
    simpa [Aanti] using this
  | succ m ih =>
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).neg).add
      (ih.const_mul (((m + 1 : ℕ) : ℝ)))
    simp only [neg_zero, mul_zero, add_zero] at this
    exact this.congr fun t => by simp [Aanti]

/-- ORACLE: spectral-theory/GammaFunction.v : Aanti_lim0. -/
theorem Aanti_lim0 (n : ℕ) : Tendsto (fun N : ℕ => Aanti n N) atTop (𝓝 0) :=
  (Aanti_tendsto_atTop n).comp tendsto_natCast_atTop_atTop

/-- ORACLE: spectral-theory/GammaFunction.v : gam. -/
noncomputable def gam (n : ℕ) (t : ℝ) : ℝ := t ^ n * exp (-t)

theorem continuous_gam (n : ℕ) : Continuous (gam n) := by
  unfold gam; fun_prop

/-- ORACLE: spectral-theory/GammaFunction.v : gam_newton.
`gam n` is Newton-integrable on `[0, A]`: `Aanti n` is an antiderivative there (and `gam n`
is interval-integrable). -/
theorem gam_newton (n : ℕ) (A : ℝ) (_hA : 0 ≤ A) :
    (∀ x ∈ Icc 0 A, HasDerivAt (Aanti n) (gam n x) x) ∧
      IntervalIntegrable (gam n) volume 0 A :=
  ⟨fun x _ => Aanti_deriv n x, (continuous_gam n).intervalIntegrable 0 A⟩

/-- ORACLE: spectral-theory/GammaFunction.v : newton_val.
`∫₀^A tⁿ e^{-t} dt = Aanti n A - Aanti n 0` (valid for every `A`). -/
theorem newton_val (n : ℕ) (A : ℝ) : ∫ t in (0 : ℝ)..A, gam n t = Aanti n A - Aanti n 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Aanti_deriv n x)
    ((continuous_gam n).intervalIntegrable 0 A)

/-- ORACLE: spectral-theory/GammaFunction.v : gamma_factorial. -/
theorem gamma_factorial (n : ℕ) :
    Tendsto (fun N : ℕ => Aanti n N - Aanti n 0) atTop (𝓝 (n ! : ℝ)) := by
  have := (Aanti_lim0 n).sub (tendsto_const_nhds (x := Aanti n 0))
  rw [zero_sub, Aanti_0, neg_neg] at this
  simpa [Aanti_0] using this

/-- ORACLE: spectral-theory/GammaFunction.v : gamma_n_eq_factorial.
`∫₀^N tⁿ e^{-t} dt → n!` as `N → ∞` through `ℕ`. -/
theorem gamma_n_eq_factorial (n : ℕ) :
    Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..N, gam n t) atTop (𝓝 (n ! : ℝ)) := by
  simpa only [newton_val] using gamma_factorial n

/-- The genuine improper integral: `∫_{(0,∞)} tⁿ e^{-t} dt = n!`, from the antiderivative
alone (no use of mathlib's Gamma). -/
theorem integral_Ioi_gam (n : ℕ) : ∫ t in Ioi (0 : ℝ), gam n t = n ! := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (g' := gam n)
    (Aanti_deriv n 0).continuousAt.continuousWithinAt (fun x _ => Aanti_deriv n x) (fun x hx => by
      unfold gam; exact mul_nonneg (pow_nonneg (le_of_lt hx) n) (exp_pos _).le)
    (Aanti_tendsto_atTop n)
  rw [this, Aanti_0]
  ring

/-- Agreement with mathlib: the factorial integral is `Real.Gamma (n + 1)`. -/
theorem gam_integral_eq_Gamma (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), gam n t = Real.Gamma (n + 1) := by
  rw [Real.Gamma_eq_integral (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [gam, add_sub_cancel_right, Real.rpow_natCast]
  ring

/-- `Γ(n+1) = n!`, re-derived through the antiderivative (independent of
`Real.Gamma_nat_eq_factorial`). -/
theorem Gamma_nat_eq_factorial' (n : ℕ) : Real.Gamma (n + 1) = n ! := by
  rw [← gam_integral_eq_Gamma, integral_Ioi_gam]

/-- ORACLE: spectral-theory/GammaFunction.v : gamma_recurrence.
`(n+1)! = (n+1) · n!` in `ℝ`. -/
theorem gamma_recurrence (n : ℕ) : ((n + 1)! : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

end TDLean.Spectral.GammaFunction
