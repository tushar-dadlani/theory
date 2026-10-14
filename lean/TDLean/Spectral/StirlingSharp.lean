/-
  TDLean.Spectral.StirlingSharp

  ORACLE: spectral-theory/StirlingSharp.v

  WHAT IS PROVED. Both Rocq results. With `B(x) = x log x − x` (`Blog`), `B' = log` on
  `x > 0` (`dBlog`), and the mean value theorem on each `[N, N + 1]` telescopes to
  * `Tlog_sharp`: for `N ≥ 1`, `N log N − N + 1 ≤ Tlog N ≤ N log N − N + 1 + log N`,
  where `Tlog N = ∑_{n=1}^N log n = log N!` (`Chebyshev.Tlog_eq_ln_fact`).

  MATHLIB IDENTIFICATIONS.
  * `Tlog_sharp_factorial`: the same bracket for `Real.log N!`.
  * mathlib's `Stirling` (`Stirling.stirlingSeq n = n! / (√(2n) (n/e)^n)`, with
    `Stirling.tendsto_stirlingSeq_sqrt_pi`, `Stirling.factorial_isEquivalent_stirling`):
    `Tlog_sub_eq_log_stirlingSeq` shows `Tlog N − (N log N − N + ½ log N)` is
    `log (stirlingSeq N) + ½ log 2`, hence `tendsto_Tlog_stirling`: it tends to
    `½ log (2π)`. That is the true size of the gap the Rocq bracket leaves open.
  * mathlib's global lower bound `Stirling.le_log_factorial_stirling`
    (`N log N − N + ½ log N + ½ log 2π ≤ log N!`) is sharper than `Tlog_sharp`'s lower bound
    for every `N ≥ 2` (`Tlog_lower_weaker_than_mathlib`); at `N = 1` the Rocq bound is the
    sharper one (it is an equality: `0 = 0`).

  FINDINGS. Both true as stated, not vacuous. The bracket has width `log N`, while the truth
  (Stirling) sits at `+ ½ log N + ½ log 2π − 1 + o(1)` above the lower end: the upper bound
  overshoots by about `½ log N`, so "sharp" in the Rocq name means `O(log N)`, not the
  Stirling constant. The proof here is Rocq's (MVT per step, `exists_hasDerivAt_eq_slope`).
  Axioms: `[propext, Classical.choice, Quot.sound]` (Rocq: closed under classical `Reals`).
-/
import TDLean.Spectral.ChebyshevBound
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace TDLean.Spectral.StirlingSharp

open Filter Topology TDLean.Spectral.Chebyshev

/-- ORACLE: spectral-theory/StirlingSharp.v : Blog. `B(x) = x log x − x`. -/
noncomputable def Blog (x : ℝ) : ℝ := x * Real.log x - x

/-- ORACLE: spectral-theory/StirlingSharp.v : dBlog. `B'(x) = log x` for `x > 0`. -/
theorem dBlog (x : ℝ) (hx : 0 < x) : HasDerivAt Blog (Real.log x) x := by
  have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id x)
  convert h using 1
  simp only [id]; field_simp; ring

/-- One MVT step: `log N ≤ B(N+1) − B(N) ≤ log (N+1)` for `N ≥ 1`. -/
theorem Blog_step (N : ℝ) (hN : 1 ≤ N) :
    Real.log N ≤ Blog (N + 1) - Blog N ∧ Blog (N + 1) - Blog N ≤ Real.log (N + 1) := by
  have hpos : 0 < N := by linarith
  have hcont : ContinuousOn Blog (Set.Icc N (N + 1)) := fun y hy =>
    (dBlog y (by linarith [hy.1])).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope Blog Real.log (by linarith : N < N + 1)
    hcont (fun y hy => dBlog y (by linarith [hy.1]))
  rw [show N + 1 - N = 1 by ring, div_one] at hd
  rw [← hd]
  exact ⟨Real.log_le_log hpos hξ.1.le, Real.log_le_log (by linarith [hξ.1]) hξ.2.le⟩

/-- ORACLE: spectral-theory/StirlingSharp.v : Tlog_sharp.
    `N log N − N + 1 ≤ Tlog N ≤ N log N − N + 1 + log N` for `N ≥ 1`. -/
theorem Tlog_sharp (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N + 1 ≤ Tlog N ∧
      Tlog N ≤ (N : ℝ) * Real.log N - N + 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp [Tlog]
    · obtain ⟨lo, hi⟩ := ih hN0
      have hR : (1 : ℝ) ≤ N := by exact_mod_cast hN0
      obtain ⟨s1, s2⟩ := Blog_step N hR
      unfold Blog at s1 s2
      rw [Tlog_rec]
      push_cast
      have hl : Real.log N ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
      constructor <;> linarith

/-- `Tlog_sharp` for `log N!`. -/
theorem Tlog_sharp_factorial (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N + 1 ≤ Real.log (N.factorial : ℝ) ∧
      Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N - N + 1 + Real.log N := by
  rw [← Tlog_eq_ln_fact]; exact Tlog_sharp N hN

/-- The gap above `N log N − N + ½ log N` is `log (stirlingSeq N) + ½ log 2` (`N ≥ 1`). -/
theorem Tlog_sub_eq_log_stirlingSeq (N : ℕ) (hN : 1 ≤ N) :
    Tlog N - ((N : ℝ) * Real.log N - N + Real.log N / 2)
      = Real.log (Stirling.stirlingSeq N) + Real.log 2 / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Stirling.log_stirlingSeq_formula, Tlog_eq_ln_fact, Real.log_mul (by norm_num) hN'.ne',
    Real.log_div hN'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Stirling: `Tlog N − (N log N − N + ½ log N) → ½ log (2π)`. -/
theorem tendsto_Tlog_stirling :
    Tendsto (fun N : ℕ => Tlog N - ((N : ℝ) * Real.log N - N + Real.log N / 2)) atTop
      (𝓝 (Real.log (2 * Real.pi) / 2)) := by
  have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.log
    (Real.sqrt_pos.2 Real.pi_pos).ne').add_const (Real.log 2 / 2)
  have hv : Real.log (Real.sqrt Real.pi) + Real.log 2 / 2 = Real.log (2 * Real.pi) / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_pos.ne']; ring
  rw [hv] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (Tlog_sub_eq_log_stirlingSeq N hN).symm

/-- mathlib's Stirling lower bound beats `Tlog_sharp`'s lower bound for `N ≥ 2`. -/
theorem Tlog_lower_weaker_than_mathlib (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) * Real.log N - N + 1
      < (N : ℝ) * Real.log N - N + Real.log N / 2 + Real.log (2 * Real.pi) / 2 := by
  have h2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hpi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_pos.ne'
  have hlpi : 1 < Real.log Real.pi := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    have := Real.exp_one_lt_three; have := Real.pi_gt_three; linarith
  linarith

end TDLean.Spectral.StirlingSharp
