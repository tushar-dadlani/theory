/-
  TDLean.Spectral.MertensSecond

  ORACLE: spectral-theory/MertensSecond.v

  WHAT IS PROVED. Not Mertens' second theorem: the file proves the analytic estimate behind
  it, `∑_{n=2}^{N} 1/(n log n) = log log N + O(1)`. With `gll n = 1/(n log n)` and
  `Fll n = log (log n)`, the mean value theorem on `[n, n+1]` (`n ≥ 2`) gives the bracket
  `gll (n+1) ≤ Fll (n+1) - Fll n ≤ gll n` (`llstep`), and telescoping gives
  `log log (K+2) - log log 2 ≤ ∑_{n=2}^{K+1} gll n` and
  `∑_{n=3}^{K+2} gll n ≤ log log (K+2) - log log 2` (`iterated_log_bracket`).
  All 8 results are ported.

  MATHLIB IDENTIFICATIONS. Rocq `ln` is `Real.log` (all arguments here are `≥ 2`, or the
  monotonicity lemma assumes `0 < a`); `derivable_pt_lim` is `HasDerivAt`
  (`CoqReals.derivable_pt_lim_iff`), so `dLL` is
  `HasDerivAt (fun u ↦ log (log u)) (t log t)⁻¹ t`; Rocq's `MVT_cor2` is
  `exists_hasDerivAt_eq_slope`. `Rsum f a K = ∑ i ∈ range K, f (a + i)`
  (`ChebyshevBound.Rsum`).

  FINDINGS. True as stated; nothing vacuous. The file name promises Mertens' second theorem
  `∑_{p ≤ N} 1/p = log log N + O(1)`; that is not proved here (no primes occur). Rocq's
  `gll 0 = gll 1 = 0` (`/0 = 0`) matches Lean and is never used.
  Axioms: Rocq classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ChebyshevBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TDLean.Spectral.MertensSecond

open Finset Real TDLean.Spectral.ChebyshevBound

/-- ORACLE: spectral-theory/MertensSecond.v : gll. `1/(n log n)`. -/
noncomputable def gll (n : ℕ) : ℝ := ((n : ℝ) * Real.log n)⁻¹

/-- ORACLE: spectral-theory/MertensSecond.v : Fll. `log (log n)`. -/
noncomputable def Fll (n : ℕ) : ℝ := Real.log (Real.log n)

/-- ORACLE: spectral-theory/MertensSecond.v : ln_le_mono. -/
theorem ln_le_mono (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : Real.log a ≤ Real.log b :=
  Real.log_le_log ha hab

/-- ORACLE: spectral-theory/MertensSecond.v : tlnt_mono. `t log t` is monotone on `[2,∞)`. -/
theorem tlnt_mono (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) : a * Real.log a ≤ b * Real.log b := by
  have h1 : Real.log a ≤ Real.log b := ln_le_mono a b (by linarith) hab
  have h2 : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  nlinarith

/-- ORACLE: spectral-theory/MertensSecond.v : dLL. `(log log)' t = 1/(t log t)`. -/
theorem dLL (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun u => Real.log (Real.log u)) (t * Real.log t)⁻¹ t := by
  have hl : 0 < Real.log t := Real.log_pos ht
  have h := (Real.hasDerivAt_log (by linarith : t ≠ 0)).log hl.ne'
  convert h using 1
  field_simp

/-- ORACLE: spectral-theory/MertensSecond.v : llstep. The per-step MVT bracket. -/
theorem llstep (n : ℕ) (hn : 2 ≤ n) :
    gll (n + 1) ≤ Fll (n + 1) - Fll n ∧ Fll (n + 1) - Fll n ≤ gll n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : (n : ℝ) < n + 1 := by linarith
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (fun u => Real.log (Real.log u))
    (fun t => (t * Real.log t)⁻¹) hlt
    (fun x hx => ((dLL x (by linarith [hx.1])).continuousAt).continuousWithinAt)
    (fun x hx => dLL x (by linarith [hx.1]))
  have hstep : Fll (n + 1) - Fll n = (ξ * Real.log ξ)⁻¹ := by
    rw [hξ]; simp [Fll]
  have hpξ : 0 < ξ * Real.log ξ := mul_pos (by linarith) (Real.log_pos (by linarith))
  have hpn : 0 < (n : ℝ) * Real.log n := mul_pos (by linarith) (Real.log_pos (by linarith))
  rw [hstep]
  constructor
  · unfold gll; push_cast
    exact inv_anti₀ hpξ (tlnt_mono _ _ (by linarith) hξ2.le)
  · exact inv_anti₀ hpn (tlnt_mono _ _ h2 hξ1.le)

/-- ORACLE: spectral-theory/MertensSecond.v : Rsum_succ_gen. -/
theorem Rsum_succ_gen (f : ℕ → ℝ) (a n : ℕ) : Rsum f a (n + 1) = Rsum f a n + f (a + n) := by
  simp [Rsum, sum_range_succ]

/-- ORACLE: spectral-theory/MertensSecond.v : ILog_upper.
    `∑_{n=3}^{K+2} 1/(n log n) ≤ log log (K+2) - log log 2`. -/
theorem ILog_upper (K : ℕ) : Rsum (fun n => gll (n + 1)) 2 K ≤ Fll (2 + K) - Fll 2 := by
  induction K with
  | zero => simp [Rsum]
  | succ K ih =>
    rw [Rsum_succ_gen]
    have := (llstep (2 + K) (by omega)).1
    rw [show 2 + (K + 1) = 2 + K + 1 by omega]
    linarith

/-- ORACLE: spectral-theory/MertensSecond.v : ILog_lower.
    `log log (K+2) - log log 2 ≤ ∑_{n=2}^{K+1} 1/(n log n)`. -/
theorem ILog_lower (K : ℕ) : Fll (2 + K) - Fll 2 ≤ Rsum gll 2 K := by
  induction K with
  | zero => simp [Rsum]
  | succ K ih =>
    rw [Rsum_succ_gen]
    have := (llstep (2 + K) (by omega)).2
    rw [show 2 + (K + 1) = 2 + K + 1 by omega]
    linarith

/-- ORACLE: spectral-theory/MertensSecond.v : iterated_log_bracket. -/
theorem iterated_log_bracket (K : ℕ) :
    Fll (2 + K) - Fll 2 ≤ Rsum gll 2 K ∧ Rsum (fun n => gll (n + 1)) 2 K ≤ Fll (2 + K) - Fll 2 :=
  ⟨ILog_lower K, ILog_upper K⟩

/-- Finset form: `∑_{n=2}^{N} 1/(n log n)` lies within `[log log (N+1) - log log 2,
    1/(2 log 2) + log log N - log log 2]` for `N ≥ 2`. -/
theorem sum_gll_bracket (N : ℕ) (hN : 2 ≤ N) :
    Fll (N + 1) - Fll 2 ≤ ∑ n ∈ Icc 2 N, gll n ∧
      ∑ n ∈ Icc 2 N, gll n ≤ gll 2 + (Fll N - Fll 2) := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 := ⟨N - 2, by omega⟩
  have hs : ∀ K : ℕ, ∑ n ∈ Icc 2 (K + 1), gll n = Rsum gll 2 K := by
    intro K
    induction K with
    | zero => simp [Rsum]
    | succ K ih =>
      rw [Rsum_succ_gen, ← ih, sum_Icc_succ_top (by omega), show 2 + K = K + 1 + 1 by omega]
  have hs' : ∑ n ∈ Icc 2 (K + 2), gll n = gll 2 + Rsum (fun n => gll (n + 1)) 2 K := by
    rw [hs (K + 1), Rsum, Rsum, sum_range_succ']
    simp only [add_zero]
    rw [add_comm]; congr 1
  constructor
  · have := ILog_lower (K + 1)
    rw [← hs (K + 1)] at this
    rw [show K + 2 + 1 = 2 + (K + 1) by omega]; exact this
  · rw [hs', show K + 2 = 2 + K by omega]; linarith [ILog_upper K]

end TDLean.Spectral.MertensSecond
