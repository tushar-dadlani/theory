/-
  TDLean.Spectral.CLWeightAnti

  ORACLE: spectral-theory/CLWeightAnti.v

  WHAT THE ROCQ FILE PROVES. The weight `wln σ n = log(n+1) · (n+1)^{−σ}` (the weight of
  `∑ χ(n) log n · n^{−s}`) is nonnegative (`wln_nonneg`), at most `log(n+1)/(n+1)` for
  `σ ≥ 1` (`wln_le`), and decreasing from index `2` on (value at `3`) uniformly in `σ ≥ 1`
  (`wln_anti`). Ingredients, all without calculus: `log t ≤ t − 1` (`ln_le_sub1`), monotonicity
  of `exp` (`exp_mono_le`), of `x ↦ x^a` for `a ≥ 0` (`Rpower_base_mono`) and of `a ↦ x^a`
  for `x ≥ 1` (`Rpower_exp_anti`), `log y · x ≤ log x · y` for `e ≤ x ≤ y`
  (`lnx_over_x_antitone`) and its `σ`-version `log y · x^σ ≤ log x · y^σ`
  (`ln_rpow_antitone`).

  MATHLIB IDENTIFICATIONS. Rocq's `ln`, `Rpower` are `Real.log`, `Real.rpow` on the positive
  arguments used here (`CoqReals.ln_of_pos`, `Rpower_eq_rpow`; `wln_coq`). `ln_le_sub1` is
  `Real.log_le_sub_one_of_pos`, `exp_mono_le` is `Real.exp_le_exp`, `Rpower_base_mono` is
  `Real.rpow_le_rpow`, `Rpower_exp_anti` is `Real.rpow_le_rpow_of_exponent_le`. `wln_anti`
  is `AntitoneOn (wln σ) (Set.Ici 2)` (`wln_antitoneOn`).

  FINDINGS. All true as stated. The file imports `CZetaTerm2` but uses nothing from it.
  The header's remark that the weight is not decreasing from the start is right, and the
  start `2` is sharp at `σ = 1`: `wln σ 0 = 0 < wln σ 1` for every `σ` (`wln_zero_lt_one`),
  and `wln 1 1 < wln 1 2` (`log 2 / 2 < log 3 / 3`, `wln_one_lt_two`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaTerm2
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TDLean.Spectral.CLWeightAnti

open Real TDLean.Spectral.CoqReals

/-- ORACLE: spectral-theory/CLWeightAnti.v : ln_le_sub1. -/
theorem ln_le_sub1 (t : ℝ) (ht : 0 < t) : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht

/-- ORACLE: spectral-theory/CLWeightAnti.v : exp_mono_le. -/
theorem exp_mono_le (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/CLWeightAnti.v : Rpower_base_mono. -/
theorem Rpower_base_mono (x y a : ℝ) (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ a) :
    x ^ a ≤ y ^ a := Real.rpow_le_rpow hx.le hxy ha

/-- The same with Rocq's `Rpower`. -/
theorem Rpower_base_mono_coq (x y a : ℝ) (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ a) :
    Rpower x a ≤ Rpower y a := by
  rw [Rpower_eq_rpow hx, Rpower_eq_rpow (hx.trans_le hxy)]; exact Rpower_base_mono x y a hx hxy ha

/-- ORACLE: spectral-theory/CLWeightAnti.v : Rpower_exp_anti. (Monotone in the exponent for
    base `≥ 1`; the Rocq name says "anti".) -/
theorem Rpower_exp_anti (x a b : ℝ) (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

/-- ORACLE: spectral-theory/CLWeightAnti.v : lnx_over_x_antitone. -/
theorem lnx_over_x_antitone (x y : ℝ) (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y * x ≤ Real.log x * y := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlnx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hkey : Real.log (y / x) ≤ y / x - 1 := ln_le_sub1 _ (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hkey
  have hmul : (Real.log y - Real.log x) * x ≤ y - x := by
    have := mul_le_mul_of_nonneg_right hkey hx0.le
    rwa [sub_mul (y / x), div_mul_cancel₀ _ hx0.ne', one_mul] at this
  nlinarith

/-- ORACLE: spectral-theory/CLWeightAnti.v : ln_rpow_antitone. -/
theorem ln_rpow_antitone (x y sig : ℝ) (hs : 1 ≤ sig) (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y * x ^ sig ≤ Real.log x * y ^ sig := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have he1 : 1 ≤ Real.exp 1 := by simp
  have hlnx : 0 ≤ Real.log x := Real.log_nonneg (he1.trans hx)
  have hsx : x ^ sig = x * x ^ (sig - 1) := by
    rw [← Real.rpow_one_add' hx0.le (by linarith)]; ring_nf
  have hsy : y ^ sig = y * y ^ (sig - 1) := by
    rw [← Real.rpow_one_add' hy0.le (by linarith)]; ring_nf
  have hpp : x ^ (sig - 1) ≤ y ^ (sig - 1) := Rpower_base_mono x y _ hx0 hxy (by linarith)
  have hp0 : 0 < x ^ (sig - 1) := Real.rpow_pos_of_pos hx0 _
  have h1 := lnx_over_x_antitone x y hx hxy
  rw [hsx, hsy]
  calc Real.log y * (x * x ^ (sig - 1)) = (Real.log y * x) * x ^ (sig - 1) := by ring
    _ ≤ (Real.log x * y) * x ^ (sig - 1) := mul_le_mul_of_nonneg_right h1 hp0.le
    _ ≤ (Real.log x * y) * y ^ (sig - 1) :=
        mul_le_mul_of_nonneg_left hpp (mul_nonneg hlnx hy0.le)
    _ = Real.log x * (y * y ^ (sig - 1)) := by ring

/-- ORACLE (definition): spectral-theory/CLWeightAnti.v : wln. `log(n+1) · (n+1)^{−σ}`. -/
noncomputable def wln (sig : ℝ) (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-sig)

/-- `wln` with Rocq's `ln`, `Rpower`. -/
theorem wln_coq (sig : ℝ) (n : ℕ) :
    wln sig n = ln ((n : ℝ) + 1) * Rpower ((n : ℝ) + 1) (-sig) := by
  rw [wln, ln_of_pos (by positivity), Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/CLWeightAnti.v : wln_nonneg. -/
theorem wln_nonneg (sig : ℝ) (n : ℕ) : 0 ≤ wln sig n :=
  mul_nonneg (Real.log_nonneg (by simp)) (by positivity)

/-- ORACLE: spectral-theory/CLWeightAnti.v : wln_le. -/
theorem wln_le (sig : ℝ) (n : ℕ) (hs : 1 ≤ sig) :
    wln sig n ≤ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hb : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg hb
  have hstep : ((n : ℝ) + 1) ^ (-sig) ≤ ((n : ℝ) + 1) ^ (-1 : ℝ) :=
    Rpower_exp_anti _ _ _ hb (by linarith)
  rw [Real.rpow_neg_one] at hstep
  rw [wln, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hstep hl

/-- ORACLE: spectral-theory/CLWeightAnti.v : wln_anti. -/
theorem wln_anti (sig : ℝ) (n : ℕ) (hs : 1 ≤ sig) (hn : 2 ≤ n) :
    0 ≤ wln sig (n + 1) ∧ wln sig (n + 1) ≤ wln sig n := by
  refine ⟨wln_nonneg _ _, ?_⟩
  set x : ℝ := (n : ℝ) + 1
  set y : ℝ := ((n + 1 : ℕ) : ℝ) + 1
  have hx3 : 3 ≤ x := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [x]; linarith
  have hxy : x ≤ y := by simp only [x, y]; push_cast; linarith
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_three]
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hkey := ln_rpow_antitone x y sig hs he hxy
  have hpx : 0 < x ^ sig := Real.rpow_pos_of_pos hx0 _
  have hpy : 0 < y ^ sig := Real.rpow_pos_of_pos hy0 _
  change Real.log y * y ^ (-sig) ≤ Real.log x * x ^ (-sig)
  rw [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ hpy hpx]
  exact hkey

/-- `wln_anti` as mathlib's `AntitoneOn` on `{n ≥ 2}`. -/
theorem wln_antitoneOn (sig : ℝ) (hs : 1 ≤ sig) : AntitoneOn (wln sig) (Set.Ici 2) :=
  antitoneOn_nat_Ici_of_succ_le fun n hn => (wln_anti sig n hs hn).2

/-- The weight rises at the start: `wln σ 0 = 0 < wln σ 1` for every `σ`. -/
theorem wln_zero_lt_one (sig : ℝ) : wln sig 0 < wln sig 1 := by
  simp only [wln, Nat.cast_zero, zero_add, Real.log_one, zero_mul, Nat.cast_one]
  exact mul_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)

/-- At `σ = 1` it still rises from `n = 1` to `n = 2`: `log 2 / 2 < log 3 / 3`, so the start
    index `2` of `wln_anti` cannot be lowered uniformly in `σ ≥ 1`. -/
theorem wln_one_lt_two : wln 1 1 < wln 1 2 := by
  simp only [wln, Real.rpow_neg_one]
  norm_num
  -- log 2 / 2 < log 3 / 3  ⟺  3 log 2 < 2 log 3  ⟺  8 < 9
  have h : Real.log (2 ^ 3) < Real.log (3 ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

end TDLean.Spectral.CLWeightAnti
