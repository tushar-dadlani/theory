/-
  TDLean.Spectral.RPowerTail

  ORACLE: spectral-theory/RPowerTail.v

  WHAT IS PROVED. All three Rocq results, the tail of a `p`-series at a real exponent:
  * `ptail_step`: for `p > 1`, `n ≥ 1`,
    `(n+1)^{-p} ≤ (n^{-(p-1)} − (n+1)^{-(p-1)}) / (p − 1)` (mean value theorem);
  * `ptail_ub`: for `p > 1`, `N ≥ 1`, every `K`,
    `∑_{i=0}^{K} (N+i+1)^{-p} ≤ N^{-(p-1)} / (p − 1)` (telescoping);
  * `ptail_delta`: the case `p = 2 − δ`, `0 ≤ δ ≤ ½`: the sum is `≤ 2 N^{-(1-δ)}`.

  MATHLIB IDENTIFICATIONS. Rocq `Rpower (INR m) e` with `m ≥ 1` is `(m : ℝ) ^ e` (mathlib
  `rpow`; `CoqReals.Rpower_eq_rpow`, base `> 0`), `sum_f_R0 f K = ∑ i ∈ range (K+1), f i`
  (`CoqReals.sum_f_R0_eq`); the derivative of `y ↦ y^{-q}` is `CPowBase.Rpow_deriv`
  (`Real.hasDerivAt_rpow_const`). The infinite tail, a `tsum` of a summable family
  (`CZetaTerm.summable_pseries` shifted, `summable_nat_add_iff`), obeys the same bound:
  `ptail_tsum_le : ∑' i, (N+i+1)^{-p} ≤ N^{1-p} / (p − 1)`. The `_coq` forms
  (`ptail_ub_coq`, `ptail_delta_coq`) are stated with Rocq's `Rpower` and `sum_f_R0`.

  FINDINGS. All true as stated, none vacuous. The bound is the integral comparison
  `∑_{n>N} n^{-p} ≤ ∫_N^∞ x^{-p} dx`, and it is sharp to first order: at `N = 1` and `p → 1⁺`
  both sides blow up like `1/(p−1)`. `ptail_delta`'s hypothesis `0 ≤ δ` is not used
  (`δ ≤ ½` alone gives `p > 1` and `1/(1−δ) ≤ 2`). Nothing about ζ's zeros is proved here; the Rocq
  header's "Tier B" plans are not in the file. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.CPowBase
import TDLean.Spectral.CZetaTerm
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace TDLean.Spectral.RPowerTail

open Finset Filter Topology TDLean.Spectral.CoqReals

/-- ORACLE: spectral-theory/RPowerTail.v : ptail_step.
    `(n+1)^{-p} ≤ (n^{-(p-1)} − (n+1)^{-(p-1)}) / (p − 1)` for `p > 1`, `n ≥ 1`. -/
theorem ptail_step (p : ℝ) (n : ℕ) (hp : 1 < p) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ (-p) ≤ ((n : ℝ) ^ (-(p - 1)) - ((n : ℝ) + 1) ^ (-(p - 1))) / (p - 1) := by
  set q := p - 1 with hq
  have hq0 : 0 < q := by linarith
  have hu : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : ∀ y ∈ Set.Ioo (n : ℝ) (n + 1),
      HasDerivAt (fun y : ℝ => y ^ (-q)) (-q * y ^ (-p)) y := fun y hy => by
    have hy0 : 0 < y := by linarith [hy.1]
    have := Real.hasDerivAt_rpow_const (p := -q) (Or.inl hy0.ne')
    convert this using 2; rw [hq]; ring_nf
  have hc : ContinuousOn (fun y : ℝ => y ^ (-q)) (Set.Icc (n : ℝ) (n + 1)) := fun y hy =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hy.1] : (0 : ℝ) < y).ne'))
      |>.continuousWithinAt
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-q))
    (fun y => -q * y ^ (-p)) (by linarith : (n : ℝ) < n + 1) hc hd
  rw [show (n : ℝ) + 1 - n = 1 by ring, div_one] at hξd
  have hmono : ((n : ℝ) + 1) ^ (-p) ≤ ξ ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hξ.1]) hξ.2.le (by linarith)
  rw [le_div_iff₀ hq0]
  nlinarith

/-- ORACLE: spectral-theory/RPowerTail.v : ptail_ub.
    `∑_{i=0}^{K} (N+i+1)^{-p} ≤ N^{-(p-1)} / (p − 1)` for `p > 1`, `N ≥ 1`. -/
theorem ptail_ub (p : ℝ) (N K : ℕ) (hp : 1 < p) (hN : 1 ≤ N) :
    ∑ i ∈ range (K + 1), (((N + i : ℕ) : ℝ) + 1) ^ (-p)
      ≤ (p - 1)⁻¹ * (N : ℝ) ^ (-(p - 1)) := by
  have hq : 0 < p - 1 := by linarith
  set t : ℕ → ℝ := fun i => ((N + i : ℕ) : ℝ) ^ (-(p - 1)) / (p - 1) with ht
  calc ∑ i ∈ range (K + 1), (((N + i : ℕ) : ℝ) + 1) ^ (-p)
      ≤ ∑ i ∈ range (K + 1), (t i - t (i + 1)) := by
        refine sum_le_sum fun i _ => ?_
        have := ptail_step p (N + i) hp (by omega)
        simp only [ht, ← sub_div]
        convert this using 3; push_cast; ring_nf
    _ = t 0 - t (K + 1) := sum_range_sub' t (K + 1)
    _ ≤ t 0 := by
        have : 0 ≤ t (K + 1) := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hq.le
        linarith
    _ = (p - 1)⁻¹ * (N : ℝ) ^ (-(p - 1)) := by simp [ht, div_eq_inv_mul]

/-- ORACLE: spectral-theory/RPowerTail.v : ptail_delta.
    `p = 2 − δ`, `0 ≤ δ ≤ ½`: `∑_{i=0}^{K} (N+i+1)^{-(2-δ)} ≤ 2 N^{-(1-δ)}`. -/
theorem ptail_delta (d : ℝ) (N K : ℕ) (_hd0 : 0 ≤ d) (hd2 : d ≤ 2⁻¹) (hN : 1 ≤ N) :
    ∑ i ∈ range (K + 1), (((N + i : ℕ) : ℝ) + 1) ^ (-(2 - d))
      ≤ 2 * (N : ℝ) ^ (-(1 - d)) := by
  have h := ptail_ub (2 - d) N K (by linarith) hN
  rw [show 2 - d - 1 = 1 - d by ring] at h
  have hinv : (1 - d)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hpos : 0 ≤ (N : ℝ) ^ (-(1 - d)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith

/-- The infinite tail obeys the same bound: `∑' i, (N+i+1)^{-p} ≤ N^{-(p-1)} / (p − 1)`. -/
theorem ptail_tsum_le (p : ℝ) (N : ℕ) (hp : 1 < p) (hN : 1 ≤ N) :
    ∑' i : ℕ, (((N + i : ℕ) : ℝ) + 1) ^ (-p) ≤ (p - 1)⁻¹ * (N : ℝ) ^ (-(p - 1)) := by
  have hs : Summable fun i : ℕ => (((N + i : ℕ) : ℝ) + 1) ^ (-p) := by
    have := (summable_nat_add_iff N).2 (CZetaTerm.summable_pseries p hp)
    simpa [add_comm] using this
  refine hs.tsum_le_of_sum_range_le fun n => ?_
  rcases n with _ | K
  · simp only [range_zero, sum_empty]
    exact mul_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact ptail_ub p N K hp hN

/-- `ptail_ub` with Rocq's `sum_f_R0` and `Rpower`. -/
theorem ptail_ub_coq (p : ℝ) (N K : ℕ) (hp : 1 < p) (hN : 1 ≤ N) :
    sum_f_R0 (fun i => Rpower ((N + i + 1 : ℕ) : ℝ) (-p)) K
      ≤ (p - 1)⁻¹ * Rpower (N : ℝ) (-(p - 1)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_f_R0_eq, Rpower_eq_rpow hN']
  convert ptail_ub p N K hp hN using 2 with i _
  rw [Rpower_eq_rpow (by positivity)]; push_cast; ring_nf

/-- `ptail_delta` with Rocq's `sum_f_R0` and `Rpower`. -/
theorem ptail_delta_coq (d : ℝ) (N K : ℕ) (hd0 : 0 ≤ d) (hd2 : d ≤ 2⁻¹) (hN : 1 ≤ N) :
    sum_f_R0 (fun i => Rpower ((N + i + 1 : ℕ) : ℝ) (-(2 - d))) K
      ≤ 2 * Rpower (N : ℝ) (-(1 - d)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_f_R0_eq, Rpower_eq_rpow hN']
  convert ptail_delta d N K hd0 hd2 hN using 2 with i _
  rw [Rpower_eq_rpow (by positivity)]; push_cast; ring_nf

end TDLean.Spectral.RPowerTail
