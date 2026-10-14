/-
  TDLean.Spectral.RPowerLogTail

  ORACLE: spectral-theory/RPowerLogTail.v

  WHAT IS PROVED. All three Rocq results, the log-weighted `p`-series tail:
  * `ln_le_pow`: for `d > 0`, `u ≥ 1`, `log u ≤ u^d / (d e)` — from `v ≤ e^{v−1}` at
    `v = d log u` (`Real.add_one_le_exp`); sharp, with equality at `u = e^{1/d}`
    (`ln_le_pow_eq`, beyond Rocq);
  * `Rpower_base_le`: `x^d ≤ y^d` for `0 < x ≤ y`, `d ≥ 0` (Rocq's `Rpower`);
  * `logptail_ub`: for `0 < d ≤ 1/4`, `N ≥ 1`, every `K`,
      `∑_{i=0}^{K} log(N+i+2) · (N+i+1)^{−(2−d)} ≤ 4/(d e) · N^{−(1−2d)}`:
    the log is absorbed into the exponent (`(N+i+2)^d ≤ 2 (N+i+1)^d`), turning `−(2−d)` into
    `−(2−2d)`, and wave 4's `RPowerTail.ptail_ub` at `p = 2 − 2d` finishes.
  Beyond Rocq: the infinite tail is summable with the same bound (`logptail_tsum_le`), and
  `logptail_ub_coq` restates `logptail_ub` with Rocq's `sum_f_R0`, `ln`, `Rpower`.

  MATHLIB IDENTIFICATIONS. Rocq's `ln`, `Rpower` on positive arguments are `Real.log`, `rpow`
  (`CoqReals.ln_of_pos`, `Rpower_eq_rpow`); `INR (S (N+i))` is `((N+i : ℕ) : ℝ) + 1`;
  `sum_f_R0 f K = ∑ i ∈ range (K+1), f i`. `ln_le_pow` is the sharp form of mathlib's
  `Real.log_le_rpow_div` (`log x ≤ x^ε/ε`, off by the factor `e`); `Rpower_base_le` is
  `Real.rpow_le_rpow`. The summability of the tail is that of `∑ n^{−(2−2d)}`
  (`CZetaTerm.summable_pseries`, i.e. mathlib's `Real.summable_nat_rpow_inv` shifted).

  FINDINGS. All true as stated, none vacuous. The hypothesis `d ≤ 1/4` is used only for
  `1/(1−2d) ≤ 2`. The header's plan (`d = 1/log T` giving one extra log for ζ′) is
  motivation; it is not a theorem of the file, and nothing about ζ or its zeros is proved
  here. (`ZetaDerivBound` reaches `|ζ′| = O(log² t)` by a different, telescoping tail.)
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPowBase
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.RPowerTail
import TDLean.Spectral.ZetaLogBound

namespace TDLean.Spectral.RPowerLogTail

open Finset Filter Topology TDLean.Spectral.CoqReals

/-! ## A. A logarithm is dominated by any positive power -/

/-- ORACLE: spectral-theory/RPowerLogTail.v : ln_le_pow.
`log u ≤ u^d / (d e)` for `d > 0`, `u ≥ 1`. -/
theorem ln_le_pow (d u : ℝ) (hd : 0 < d) (hu : 1 ≤ u) :
    Real.log u ≤ (d * Real.exp 1)⁻¹ * u ^ d := by
  have hu0 : 0 < u := by linarith
  have h := Real.add_one_le_exp (d * Real.log u - 1)
  rw [sub_add_cancel, Real.exp_sub, mul_comm d, ← Real.rpow_def_of_pos hu0] at h
  have he := Real.exp_pos 1
  rw [le_div_iff₀ he] at h
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hd he)]
  linarith

/-- Sharpness of `ln_le_pow`: equality at `u = e^{1/d}`. -/
theorem ln_le_pow_eq (d : ℝ) (hd : 0 < d) :
    Real.log (Real.exp d⁻¹) = (d * Real.exp 1)⁻¹ * Real.exp d⁻¹ ^ d := by
  rw [Real.log_exp, ← Real.exp_mul, inv_mul_cancel₀ hd.ne', mul_inv, mul_assoc,
    inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one]

/-- `ln_le_pow` with Rocq's `ln` and `Rpower`. -/
theorem ln_le_pow_coq (d u : ℝ) (hd : 0 < d) (hu : 1 ≤ u) :
    ln u ≤ (d * Real.exp 1)⁻¹ * Rpower u d := by
  rw [ln_of_pos (by linarith), Rpower_eq_rpow (by linarith)]; exact ln_le_pow d u hd hu

/-! ## B. `Rpower` is monotone in the base -/

/-- ORACLE: spectral-theory/RPowerLogTail.v : Rpower_base_le.
`x^d ≤ y^d` for `0 < x ≤ y`, `d ≥ 0` (mathlib's `Real.rpow_le_rpow`). -/
theorem Rpower_base_le (x y d : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hd : 0 ≤ d) :
    Rpower x d ≤ Rpower y d := by
  rw [Rpower_eq_rpow hx, Rpower_eq_rpow (hx.trans_le hxy)]
  exact Real.rpow_le_rpow hx.le hxy hd

/-! ## C. The log-weighted tail -/

/-- The per-term estimate: `log(x+1) · x^{−(2−d)} ≤ 2/(d e) · x^{−(2−2d)}` for `x ≥ 1`,
`0 < d ≤ 1`. -/
theorem logterm_le (d x : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (hx : 1 ≤ x) :
    Real.log (x + 1) * x ^ (-(2 - d)) ≤ 2 / (d * Real.exp 1) * x ^ (-(2 - 2 * d)) := by
  have hx0 : 0 < x := by linarith
  have hc : 0 < (d * Real.exp 1)⁻¹ := inv_pos.2 (mul_pos hd (Real.exp_pos 1))
  have hln := ln_le_pow d (x + 1) hd (by linarith)
  have hb : (x + 1) ^ d ≤ (2 * x) ^ d := Real.rpow_le_rpow (by linarith) (by linarith) hd.le
  rw [Real.mul_rpow (by norm_num) hx0.le] at hb
  have h2d : (2 : ℝ) ^ d ≤ 2 := by
    calc (2 : ℝ) ^ d ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
      _ = 2 := Real.rpow_one 2
  have hxd : 0 < x ^ d := Real.rpow_pos_of_pos hx0 d
  have hln2 : Real.log (x + 1) ≤ 2 / (d * Real.exp 1) * x ^ d := by
    rw [div_eq_mul_inv, mul_comm 2, mul_assoc]
    refine hln.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    nlinarith
  have hq : 0 ≤ x ^ (-(2 - d)) := (Real.rpow_pos_of_pos hx0 _).le
  calc Real.log (x + 1) * x ^ (-(2 - d))
      ≤ 2 / (d * Real.exp 1) * x ^ d * x ^ (-(2 - d)) := mul_le_mul_of_nonneg_right hln2 hq
    _ = 2 / (d * Real.exp 1) * x ^ (-(2 - 2 * d)) := by
        rw [mul_assoc, ← Real.rpow_add hx0]; ring_nf

/-- ORACLE: spectral-theory/RPowerLogTail.v : logptail_ub.
`∑_{i=0}^{K} log(N+i+2) · (N+i+1)^{−(2−d)} ≤ 4/(d e) · N^{−(1−2d)}` for `0 < d ≤ 1/4`,
`N ≥ 1`. -/
theorem logptail_ub (d : ℝ) (N K : ℕ) (hd : 0 < d) (hd4 : d ≤ 4⁻¹) (hN : 1 ≤ N) :
    ∑ i ∈ range (K + 1),
        Real.log (((N + i : ℕ) : ℝ) + 2) * (((N + i : ℕ) : ℝ) + 1) ^ (-(2 - d))
      ≤ 4 / (d * Real.exp 1) * (N : ℝ) ^ (-(1 - 2 * d)) := by
  have hc : 0 < 2 / (d * Real.exp 1) := div_pos (by norm_num) (mul_pos hd (Real.exp_pos 1))
  have hstep : ∀ i ∈ range (K + 1),
      Real.log (((N + i : ℕ) : ℝ) + 2) * (((N + i : ℕ) : ℝ) + 1) ^ (-(2 - d))
        ≤ 2 / (d * Real.exp 1) * (((N + i : ℕ) : ℝ) + 1) ^ (-(2 - 2 * d)) := by
    intro i _
    have := logterm_le d (((N + i : ℕ) : ℝ) + 1) hd (by linarith)
      (by linarith [(Nat.cast_nonneg (N + i) : (0 : ℝ) ≤ _)])
    rwa [add_assoc, one_add_one_eq_two] at this
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum]
  have HT := RPowerTail.ptail_ub (2 - 2 * d) N K (by linarith) hN
  rw [show 2 - 2 * d - 1 = 1 - 2 * d by ring] at HT
  have hpos : 0 ≤ (N : ℝ) ^ (-(1 - 2 * d)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hinv : (1 - 2 * d)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc 2 / (d * Real.exp 1) *
        ∑ i ∈ range (K + 1), (((N + i : ℕ) : ℝ) + 1) ^ (-(2 - 2 * d))
      ≤ 2 / (d * Real.exp 1) * ((1 - 2 * d)⁻¹ * (N : ℝ) ^ (-(1 - 2 * d))) :=
        mul_le_mul_of_nonneg_left HT hc.le
    _ ≤ 2 / (d * Real.exp 1) * (2 * (N : ℝ) ^ (-(1 - 2 * d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hpos) hc.le
    _ = 4 / (d * Real.exp 1) * (N : ℝ) ^ (-(1 - 2 * d)) := by ring

/-- The infinite log-weighted tail converges, with the same bound. -/
theorem logptail_tsum_le (d : ℝ) (N : ℕ) (hd : 0 < d) (hd4 : d ≤ 4⁻¹) (hN : 1 ≤ N) :
    Summable (fun i : ℕ =>
        Real.log (((N + i : ℕ) : ℝ) + 2) * (((N + i : ℕ) : ℝ) + 1) ^ (-(2 - d))) ∧
      ∑' i : ℕ, Real.log (((N + i : ℕ) : ℝ) + 2) * (((N + i : ℕ) : ℝ) + 1) ^ (-(2 - d))
        ≤ 4 / (d * Real.exp 1) * (N : ℝ) ^ (-(1 - 2 * d)) := by
  set f : ℕ → ℝ := fun i =>
    Real.log (((N + i : ℕ) : ℝ) + 2) * (((N + i : ℕ) : ℝ) + 1) ^ (-(2 - d))
  have hf : ∀ i, 0 ≤ f i := fun i =>
    mul_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg (N + i) : (0 : ℝ) ≤ _)]))
      (Real.rpow_nonneg (by positivity) _)
  have hB : 0 ≤ 4 / (d * Real.exp 1) * (N : ℝ) ^ (-(1 - 2 * d)) :=
    mul_nonneg (div_nonneg (by norm_num) (mul_pos hd (Real.exp_pos 1)).le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsum : ∀ n, ∑ i ∈ range n, f i ≤ 4 / (d * Real.exp 1) * (N : ℝ) ^ (-(1 - 2 * d)) := by
    intro n
    rcases n with _ | K
    · simpa using hB
    · exact logptail_ub d N K hd hd4 hN
  have hs := summable_of_sum_range_le hf hsum
  exact ⟨hs, hs.tsum_le_of_sum_range_le hsum⟩

/-- `logptail_ub` with Rocq's `sum_f_R0`, `ln` and `Rpower`. -/
theorem logptail_ub_coq (d : ℝ) (N K : ℕ) (hd : 0 < d) (hd4 : d ≤ 4⁻¹) (hN : 1 ≤ N) :
    sum_f_R0 (fun i => ln ((N + i + 2 : ℕ) : ℝ) * Rpower ((N + i + 1 : ℕ) : ℝ) (-(2 - d))) K
      ≤ 4 / (d * Real.exp 1) * Rpower (N : ℝ) (-(1 - 2 * d)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_f_R0_eq, Rpower_eq_rpow hN']
  convert logptail_ub d N K hd hd4 hN using 2 with i _
  rw [ln_of_pos (by positivity), Rpower_eq_rpow (by positivity)]; push_cast; ring_nf

end TDLean.Spectral.RPowerLogTail
