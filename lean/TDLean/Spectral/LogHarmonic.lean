/-
  TDLean.Spectral.LogHarmonic

  ORACLE: spectral-theory/LogHarmonic.v

  WHAT IS PROVED. The log-harmonic sum `Slh N = ∑_{m=1}^{N} log m / m` is
  `½ log² N + O(1)`: for `N ≥ 3`,
  `½ log² N - (½ log² 4 - Slh 3) ≤ Slh N ≤ ½ log² N + (Slh 3 - ½ log² 3)` (`log_harmonic`).
  Tools: `Alh x = ½ log² x` has derivative `log x / x` (`dAlh`), `log t / t` is decreasing on
  `[3,∞)` (`lnx_dec`), and the mean value theorem per unit step.
  All 7 results are ported.

  MATHLIB IDENTIFICATIONS. Rocq `ln` is `Real.log` (arguments `≥ 1` throughout, and
  `Real.log 0 = 0` matches Rocq's `ln 0` at `m = 0`, which does not occur); `derivable_pt_lim`
  is `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`); `MVT_cor2` is
  `exists_hasDerivAt_eq_slope`. `Slh N = Rls (seq 1 N) _` (`RealMobius.Rls`) is the Finset
  sum `∑ m ∈ Icc 1 N, log m / m` (`Slh_eq_sum`). The two constants are bounded explicitly
  (`log_harmonic_abs`: `|Slh N - ½ log² N| ≤ 1` for `N ≥ 3`).

  FINDINGS. True as stated; nothing vacuous. `lnx_dec` is proved without the mean value
  theorem: `log (b/a) ≤ b/a - 1` and `log a ≥ 1` (from `exp 1 ≤ 3`).
  Axioms: Rocq classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RealMobius
import TDLean.Spectral.ChebyshevBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TDLean.Spectral.LogHarmonic

open Finset Real TDLean.Spectral.RealMobius

/-- ORACLE: spectral-theory/LogHarmonic.v : Alh. `½ log² x`. -/
noncomputable def Alh (x : ℝ) : ℝ := 2⁻¹ * (Real.log x * Real.log x)

/-- ORACLE: spectral-theory/LogHarmonic.v : Slh. `∑_{m=1}^{N} log m / m`. -/
noncomputable def Slh (N : ℕ) : ℝ := Rls (List.range' 1 N) (fun m => Real.log m / m)

/-- ORACLE: spectral-theory/LogHarmonic.v : dAlh. `(½ log² x)' = log x / x`. -/
theorem dAlh (x : ℝ) (hx : 0 < x) : HasDerivAt Alh (Real.log x / x) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have h := (hl.mul hl).const_mul (2⁻¹ : ℝ)
  convert h using 1
  field_simp
  ring

/-- ORACLE: spectral-theory/LogHarmonic.v : lnx_dec. `log t / t` is decreasing on `[3,∞)`. -/
theorem lnx_dec (a b : ℝ) (ha : 3 ≤ a) (hab : a ≤ b) : Real.log b / b ≤ Real.log a / a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla1 : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha0]
    linarith [Real.exp_one_lt_d9]
  have hq : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hb0.ne' ha0.ne'] at hq
  have hkey : a * Real.log b ≤ b * Real.log a := by
    have h1 : a * (Real.log b - Real.log a) ≤ b - a := by
      have := mul_le_mul_of_nonneg_left hq ha0.le
      have e : a * (b / a - 1) = b - a := by field_simp
      linarith
    nlinarith
  rw [div_le_div_iff₀ hb0 ha0]; linarith

/-- ORACLE: spectral-theory/LogHarmonic.v : Rls_nil. -/
theorem Rls_nil {A : Type*} (f : A → ℝ) : Rls [] f = 0 := rfl

/-- ORACLE: spectral-theory/LogHarmonic.v : Slh_succ. -/
theorem Slh_succ (y : ℕ) : Slh (y + 1) = Slh y + Real.log (y + 1 : ℕ) / (y + 1 : ℕ) := by
  unfold Slh
  rw [List.range'_concat, Rls_app]
  simp [Rls, add_comm]

/-- `Slh N = ∑_{m ∈ [1, N]} log m / m`. -/
theorem Slh_eq_sum (N : ℕ) : Slh N = ∑ m ∈ Icc 1 N, Real.log m / m := by
  induction N with
  | zero => simp [Slh, Rls]
  | succ N ih => rw [Slh_succ, ih, sum_Icc_succ_top (by omega)]

/-- One unit step of the mean value theorem for `Alh`. -/
theorem Alh_step (x : ℝ) (hx : 0 < x) :
    ∃ ξ, x < ξ ∧ ξ < x + 1 ∧ Alh (x + 1) - Alh x = Real.log ξ / ξ := by
  obtain ⟨ξ, ⟨h1, h2⟩, hξ⟩ := exists_hasDerivAt_eq_slope Alh (fun t => Real.log t / t)
    (by linarith : x < x + 1)
    (fun y hy => (dAlh y (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => dAlh y (by linarith [hy.1]))
  exact ⟨ξ, h1, h2, by rw [hξ]; ring⟩

/-- ORACLE: spectral-theory/LogHarmonic.v : lh_upper. -/
theorem lh_upper (N : ℕ) (hN : 3 ≤ N) :
    Slh N ≤ 2⁻¹ * (Real.log N * Real.log N) + (Slh 3 - 2⁻¹ * (Real.log 3 * Real.log 3)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨ξ, h1, h2, hξ⟩ := Alh_step N (by linarith)
    have hdec : Real.log (N + 1 : ℝ) / (N + 1 : ℝ) ≤ Real.log ξ / ξ :=
      lnx_dec ξ _ (by linarith) h2.le
    rw [Slh_succ N]; push_cast
    unfold Alh at hξ
    linarith

/-- ORACLE: spectral-theory/LogHarmonic.v : lh_lower. -/
theorem lh_lower (N : ℕ) (hN : 3 ≤ N) :
    2⁻¹ * (Real.log (N + 1 : ℕ) * Real.log (N + 1 : ℕ)) -
      (2⁻¹ * (Real.log (4 : ℕ) * Real.log (4 : ℕ)) - Slh 3) ≤ Slh N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨ξ, h1, h2, hξ⟩ := Alh_step ((N : ℝ) + 1) (by linarith)
    have hdec : Real.log ξ / ξ ≤ Real.log (N + 1 : ℝ) / (N + 1 : ℝ) :=
      lnx_dec _ ξ (by linarith) h1.le
    rw [Slh_succ N]; push_cast at ih ⊢
    unfold Alh at hξ
    linarith

/-- ORACLE: spectral-theory/LogHarmonic.v : log_harmonic.
    `∑_{m ≤ N} log m / m = ½ log² N + O(1)`, with explicit constants. -/
theorem log_harmonic (N : ℕ) (hN : 3 ≤ N) :
    2⁻¹ * (Real.log N * Real.log N) - (2⁻¹ * (Real.log (4 : ℕ) * Real.log (4 : ℕ)) - Slh 3)
        ≤ Slh N ∧
      Slh N ≤ 2⁻¹ * (Real.log N * Real.log N) + (Slh 3 - 2⁻¹ * (Real.log 3 * Real.log 3)) := by
  refine ⟨le_trans ?_ (lh_lower N hN), lh_upper N hN⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmono : Real.log N ≤ Real.log (N + 1 : ℕ) := by
    apply Real.log_le_log hN0; push_cast; linarith
  have hpos : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  nlinarith

/-- The two constants are at most `1` in size: `|Slh N - ½ log² N| ≤ 1` for `N ≥ 3`. -/
theorem log_harmonic_abs (N : ℕ) (hN : 3 ≤ N) :
    |Slh N - 2⁻¹ * (Real.log N * Real.log N)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := log_harmonic N hN
  have hS3 : Slh 3 = Real.log 2 / 2 + Real.log 3 / 3 := by
    rw [Slh_eq_sum]; simp [sum_Icc_succ_top]
  have h4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hl3 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← h4]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hl3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [abs_le]; rw [hS3, h4] at h1; rw [hS3] at h2
  constructor <;> nlinarith

end TDLean.Spectral.LogHarmonic
