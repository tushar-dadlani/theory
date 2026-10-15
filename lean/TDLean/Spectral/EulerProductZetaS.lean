/-
  TDLean.Spectral.EulerProductZetaS

  ORACLE: spectral-theory/EulerProductZetaS.v

  WHAT IS PROVED. The Euler product at real `s > 1`, factor by factor and as a whole:
  * `geom_sum_cv`: `Σ_{k ≤ K} q^k → 1/(1 − q)` for `|q| < 1`;
  * `Rpower_neg_pos_lt1`: `0 < p^{−s} < 1` for `s > 0`, `p > 1`;
  * `euler_factor_s`: `Σ_{k ≤ K} (p^{−s})^k → (1 − p^{−s})^{−1}` for `s > 0`, `p ≥ 2`;
  * `Rpower_neg1`, `euler_factor_s_at_1`: `p^{−1} = 1/p`, `(1 − p^{−1})^{−1} = p/(p − 1)`;
  * `convergent_euler_product_s`: `euler_factor_s` together with
    `∏_{p ≤ N+1 prime} (1 − p^{−s})^{−1} → zeta_cont s` (`EulerProductZetaCont.euler_product_zeta`).
  All 6 Rocq results are ported.

  TRANSCRIPTION. `Rpower p y` is `p ^ y` (rpow; `CoqReals.Rpower_eq_rpow`, base `p > 0` in every
  statement); `Un_cv`, `sum_f_R0` as in `DICTIONARY.md`; Rocq's `zeta_cont s Hs0 Hs1` is
  `Ell2ZetaCont.zeta_cont s` (proof arguments kept as unused hypotheses).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `geom_hasSum`, `euler_factor_s_hasSum`: the `HasSum` forms (`hasSum_geometric_of_abs_lt_one`).
  * `convergent_euler_product_zetaSeries`: the limit is `Re ζ(s)` of `TDLean.Zeta.zetaSeries`, and
    the product is mathlib's `∏_{p ∈ Nat.primesBelow (N+2)}` (`Zfactor_primes_upto_eq_s`).
  * `euler_product_one_tendsto_atTop`: the header's claim that at `s = 1` the product
    `∏_{p ≤ N+1} (1 − 1/p)^{−1}` DIVERGES, proved (it dominates the harmonic sum,
    `EulerProductZetaCont.dzeta_le_euler` at `s = 1`).

  FINDINGS. All true as stated, none vacuous. In `convergent_euler_product_s` the hypotheses
  `0 < s`, `s ≠ 1` are implied by `1 < s`; in `euler_factor_s` only `p > 1` is used. The
  "depth/breadth" reading is interpretation: the content is the geometric series plus the
  (already proved) real Euler product; nothing about `s ≤ 1` beyond the divergence at `1` added
  here. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeInfinities
import TDLean.Spectral.EulerProductZetaCont
import Mathlib.Analysis.PSeries

namespace TDLean.Spectral.EulerProductZetaS

open Filter Topology Finset TDLean.Spectral.EulerProductR TDLean.Spectral.EulerProductZeta
  TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaCont TDLean.Spectral.EulerProductZetaCont

/-- The general geometric series, `HasSum` form. -/
theorem geom_hasSum (q : ℝ) (hq : |q| < 1) : HasSum (fun k : ℕ => q ^ k) (1 - q)⁻¹ :=
  hasSum_geometric_of_abs_lt_one hq

/-- ORACLE: spectral-theory/EulerProductZetaS.v : geom_sum_cv.
`Σ_{k ≤ K} q^k → 1/(1 − q)` for `|q| < 1`. -/
theorem geom_sum_cv (q : ℝ) (hq : |q| < 1) :
    Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), q ^ k) atTop (𝓝 (1 - q)⁻¹) :=
  (geom_hasSum q hq).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/EulerProductZetaS.v : Rpower_neg_pos_lt1.
`0 < p^{−s} < 1` for `s > 0`, `p > 1`. -/
theorem Rpower_neg_pos_lt1 (s p : ℝ) (hs : 0 < s) (hp : 1 < p) :
    0 < p ^ (-s) ∧ p ^ (-s) < 1 :=
  ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)⟩

/-- Rocq's `Rpower` statement, literally: `0 < Rpower p (−s) < 1`. -/
theorem Rpower_neg_pos_lt1_coq (s p : ℝ) (hs : 0 < s) (hp : 1 < p) :
    0 < CoqReals.Rpower p (-s) ∧ CoqReals.Rpower p (-s) < 1 := by
  rw [CoqReals.Rpower_eq_rpow (by linarith)]; exact Rpower_neg_pos_lt1 s p hs hp

/-- The per-prime factor as a sum, `HasSum` form. -/
theorem euler_factor_s_hasSum (s p : ℝ) (hs : 0 < s) (hp : 2 ≤ p) :
    HasSum (fun k : ℕ => (p ^ (-s)) ^ k) (1 - p ^ (-s))⁻¹ := by
  obtain ⟨h0, h1⟩ := Rpower_neg_pos_lt1 s p hs (by linarith)
  exact geom_hasSum _ (by rw [abs_of_pos h0]; exact h1)

/-- ORACLE: spectral-theory/EulerProductZetaS.v : euler_factor_s.
`Σ_{k ≤ K} (p^{−s})^k → (1 − p^{−s})^{−1}` for `s > 0`, `p ≥ 2`. -/
theorem euler_factor_s (s p : ℝ) (hs : 0 < s) (hp : 2 ≤ p) :
    Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), (p ^ (-s)) ^ k) atTop
      (𝓝 (1 - p ^ (-s))⁻¹) :=
  (euler_factor_s_hasSum s p hs hp).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/EulerProductZetaS.v : Rpower_neg1. `p^{−1} = 1/p`. -/
theorem Rpower_neg1 (p : ℝ) (_hp : 0 < p) : p ^ (-1 : ℝ) = p⁻¹ := Real.rpow_neg_one p

/-- ORACLE: spectral-theory/EulerProductZetaS.v : euler_factor_s_at_1.
`(1 − p^{−1})^{−1} = p/(p − 1)`. -/
theorem euler_factor_s_at_1 (p : ℝ) (hp : 2 ≤ p) : (1 - p ^ (-1 : ℝ))⁻¹ = p / (p - 1) := by
  rw [Rpower_neg1 p (by linarith)]
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  field_simp

/-- ORACLE: spectral-theory/EulerProductZetaS.v : convergent_euler_product_s.
For `s > 1`: each factor is its geometric series, and
`∏_{p ≤ N+1 prime} (1 − p^{−s})^{−1} → zeta_cont s`. -/
theorem convergent_euler_product_s (s : ℝ) (_Hs0 : 0 < s) (_Hs1 : s ≠ 1) (Hs : 1 < s) :
    (∀ p : ℝ, 2 ≤ p →
      Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), (p ^ (-s)) ^ k) atTop
        (𝓝 (1 - p ^ (-s))⁻¹))
    ∧ Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => (p : ℝ) ^ (-s)))
        atTop (𝓝 (zeta_cont s)) :=
  ⟨fun p hp => euler_factor_s s p (by linarith) hp,
    euler_product_zeta s (by linarith) Hs.ne' Hs⟩

/-- The same over mathlib's objects: `∏_{p < N+2 prime} (1 − p^{−s})^{−1} → Re ζ(s)`, with
`TDLean.Zeta.zetaSeries`, for every real `s > 1`. -/
theorem convergent_euler_product_zetaSeries {s : ℝ} (Hs : 1 < s) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow (N + 2), (1 - (p : ℝ) ^ (-s))⁻¹) atTop
      (𝓝 (TDLean.Zeta.zetaSeries s).re) :=
  (euler_product_zetaSeries Hs).congr fun N => Zfactor_primes_upto_eq_s s (N + 1)

/-- The harmonic sum `Σ_{n=1}^{N} 1/n` written with `z 1`. -/
theorem diag_trace_z_one (N : ℕ) :
    diag_trace (z 1) N = ∑ i ∈ range N, 1 / ((i : ℝ) + 1) := by
  rw [diag_trace_eq]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ, z, if_neg (by omega)]
    push_cast
    rw [Real.rpow_neg_one, one_div]

/-- **At `s = 1` the Euler product diverges** (the header's claim, not proved in Rocq):
`∏_{p ≤ N+1 prime} (1 − 1/p)^{−1} → +∞`. -/
theorem euler_product_one_tendsto_atTop :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => (p : ℝ) ^ (-1 : ℝ)))
      atTop atTop := by
  refine tendsto_atTop_mono (fun N => dzeta_le_euler 1 one_pos N) ?_
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun N => (diag_trace_z_one N).symm

end TDLean.Spectral.EulerProductZetaS
