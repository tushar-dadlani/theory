/-
  TDLean.Audit.RVZFinal1 -- **route T, final assembly, piece 1: the size of `℘_O(1/3)`** (Classical, Audit only).

  With `A = ζ(2/3) − 2ζ(1/3)` (`zetaAdd (1/3) (1/3)`), the addition theorem and `℘(2/3) = ℘(1/3)` give
  `A² = 3 ℘(1/3)`. The `q`-series of `ζ_O` (`RVZT1b2.zeta_hex_qseries`) at the real points `1/3`, `2/3`: the linear
  terms cancel, `π (cot(2π/3) − 2 cot(π/3)) = −√3 π`, and the Lambert tails are `≤ 32/961` each (`|q| ≤ 1/32`), so
  `‖A‖ ≥ 2` and `‖℘(1/3)‖ ≥ 4/3` (numerically `A = −5.2999`, `℘(1/3) = 9.3630`).

  * **`wp_third_norm_ge`**: `1 ≤ ‖℘_O(1/3)‖`;
  * **`u2dwp_sq`**: for `u² ℘(1/3) = 12`, `(u² ℘'(1/3))² = 432 ℘(1/3)` (`℘'² = 4℘³ − g₃`, `g₃ = ℘(1/3)³`).
-/
import TDLean.Audit.RVZRed7
import Mathlib.Analysis.Real.Pi.Bounds

open Complex PeriodPair

noncomputable section

namespace RVZFinal

open TDLean.Audit.RVZT1b RVZRed

set_option linter.style.longLine false

lemma norm_sin_real_le (x : ℝ) : ‖Complex.sin (x : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one x

lemma pi_sqrt3_ge : (5 : ℝ) ≤ Real.pi * Real.sqrt 3 := by
  have h3 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hp := Real.pi_gt_three
  nlinarith

lemma norm_qH_le : ‖qH‖ ≤ 1 / 32 := by
  rw [norm_qH]
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h5 : (32 : ℝ) ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    have h0 : (0 : ℝ) ≤ 2 := by norm_num
    calc (32 : ℝ) = 2 * 2 * 2 * 2 * 2 := by norm_num
      _ ≤ _ := by gcongr
  calc Real.exp (-(Real.pi * Real.sqrt 3)) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith [pi_sqrt3_ge])
    _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
    _ ≤ 1 / 32 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5

/-- The Lambert tail at a real point is at most `32/961`. -/
lemma tail_le (x : ℝ) :
    ‖∑' n : ℕ, qH ^ (n + 1) / (1 - qH ^ (n + 1)) * Complex.sin (2 * Real.pi * (n + 1) * (x : ℂ))‖ ≤ 32 / 961 := by
  have hg : HasSum (fun n : ℕ => (1 / 31 : ℝ) * (1 / 32) ^ n) (32 / 961) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 32 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 31)
    convert this using 1; norm_num
  refine tsum_of_norm_bounded hg fun n => ?_
  have hq := norm_qH_le
  have hq0 := norm_nonneg qH
  have hqn : ‖qH‖ ^ (n + 1) ≤ (1 / 32) ^ (n + 1) := pow_le_pow_left₀ hq0 hq _
  have hqn1 : (1 / 32 : ℝ) ^ (n + 1) ≤ 1 / 32 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hden : (31 / 32 : ℝ) ≤ ‖1 - qH ^ (n + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (qH ^ (n + 1))
    rw [norm_one, norm_pow] at this
    linarith
  have hs : ‖Complex.sin (2 * Real.pi * (n + 1) * (x : ℂ))‖ ≤ 1 := by
    rw [show (2 * Real.pi * (n + 1) * (x : ℂ)) = ((2 * Real.pi * (n + 1) * x : ℝ) : ℂ) by push_cast; ring]
    exact norm_sin_real_le _
  rw [norm_mul, norm_div, norm_pow]
  have hd0 : (0 : ℝ) < ‖1 - qH ^ (n + 1)‖ := by linarith
  calc ‖qH‖ ^ (n + 1) / ‖1 - qH ^ (n + 1)‖ * ‖Complex.sin (2 * Real.pi * (n + 1) * (x : ℂ))‖
      ≤ ‖qH‖ ^ (n + 1) / ‖1 - qH ^ (n + 1)‖ * 1 := by gcongr
    _ ≤ (1 / 32) ^ (n + 1) / (31 / 32) := by
      rw [mul_one]; exact div_le_div₀ (by positivity) hqn (by norm_num) hden
    _ = 1 / 31 * (1 / 32) ^ n := by rw [pow_succ]; ring

lemma cot_third : Complex.cot (Real.pi * (1 / 3 : ℂ)) = 1 / Real.sqrt 3 := by
  rw [show (Real.pi * (1 / 3 : ℂ)) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cot,
    Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have : Real.sqrt 3 ≠ 0 := by positivity
  push_cast; field_simp

lemma cot_two_third : Complex.cot (Real.pi * (2 / 3 : ℂ)) = -(1 / Real.sqrt 3) := by
  rw [show (Real.pi * (2 / 3 : ℂ)) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cot,
    Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have : Real.sqrt 3 ≠ 0 := by positivity
  push_cast; field_simp

lemma notMem_one_third : (1 / 3 : ℂ) ∉ hexPair.lattice := by
  rw [show (1 / 3 : ℂ) = zC 1 0 / ((3 : ℕ) : ℂ) by simp [zC]]; exact notMem_third 1 0 (by omega)

lemma notMem_two_third : (1 / 3 : ℂ) + 1 / 3 ∉ hexPair.lattice := by
  rw [show (1 / 3 : ℂ) + 1 / 3 = zC 2 0 / ((3 : ℕ) : ℂ) by simp [zC]; ring]; exact notMem_third 2 0 (by omega)

/-- **`‖ζ(2/3) − 2ζ(1/3)‖ ≥ 2`** (truth: `5.2999`). -/
theorem zetaAdd_third_norm_ge : 2 ≤ ‖hexPair.zetaAdd (1 / 3) (1 / 3)‖ := by
  have hy : ∀ x : ℝ, |((x : ℂ)).im| < Real.sqrt 3 / 2 := fun x => by
    rw [Complex.ofReal_im, abs_zero]; positivity
  have e1 := zeta_hex_qseries (hy (1 / 3)) (by push_cast; exact notMem_one_third)
  have e2 := zeta_hex_qseries (hy (2 / 3)) (by push_cast; rw [show (2 / 3 : ℂ) = 1 / 3 + 1 / 3 by ring]; exact notMem_two_third)
  have t1 := tail_le (1 / 3)
  have t2 := tail_le (2 / 3)
  push_cast at e1 e2 t1 t2
  rw [cot_third] at e1
  rw [cot_two_third] at e2
  set T1 := ∑' n : ℕ, qH ^ (n + 1) / (1 - qH ^ (n + 1)) * Complex.sin (2 * Real.pi * (n + 1) * (1 / 3 : ℂ))
  set T2 := ∑' n : ℕ, qH ^ (n + 1) / (1 - qH ^ (n + 1)) * Complex.sin (2 * Real.pi * (n + 1) * (2 / 3 : ℂ))
  have hA : hexPair.zetaAdd (1 / 3) (1 / 3) = -((Real.sqrt 3 * Real.pi : ℝ) : ℂ) + 4 * Real.pi * (T2 - 2 * T1) := by
    unfold zetaAdd
    rw [show (1 / 3 : ℂ) + 1 / 3 = 2 / 3 by ring, e1, e2]
    have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 3 ≠ 0 by positivity)
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    push_cast
    field_simp
    linear_combination 3 * hs
  have hpi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hs3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hT : ‖4 * (Real.pi : ℂ) * (T2 - 2 * T1)‖ ≤ 4 * Real.pi * (3 * (32 / 961)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    gcongr
    calc ‖T2 - 2 * T1‖ ≤ ‖T2‖ + ‖2 * T1‖ := norm_sub_le _ _
      _ = ‖T2‖ + 2 * ‖T1‖ := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ 32 / 961 + 2 * (32 / 961) := by linarith
      _ = 3 * (32 / 961) := by ring
  have hM : ‖((Real.sqrt 3 * Real.pi : ℝ) : ℂ)‖ = Real.sqrt 3 * Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hA]
  have := norm_sub_norm_le (-((Real.sqrt 3 * Real.pi : ℝ) : ℂ)) (-(4 * Real.pi * (T2 - 2 * T1)))
  rw [sub_neg_eq_add, norm_neg, norm_neg, hM] at this
  nlinarith

/-- **`ζ`-addition at `1/3`**: `A² = 3 ℘(1/3)` for `A = ζ(2/3) − 2ζ(1/3)`. -/
theorem zetaAdd_third_sq : hexPair.zetaAdd (1 / 3) (1 / 3) ^ 2 = 3 * hexPair.weierstrassP (1 / 3) := by
  have hdbl : hexPair.weierstrassP (1 / 3 + 1 / 3) = hexPair.weierstrassP (1 / 3) := by
    have e := hexPair.weierstrassP_add_coe (-(1 / 3)) hexOne
    simp only [hexOne, weierstrassP_neg] at e
    rw [show (1 / 3 : ℂ) + 1 / 3 = -(1 / 3) + 1 by ring, e]
  have hadd := hexPair.weierstrassP_add_eq notMem_one_third notMem_one_third notMem_two_third
  rw [hdbl] at hadd
  linear_combination -hadd

/-- **`‖℘_O(1/3)‖ ≥ 1`** (truth: `9.3630`). -/
theorem wp_third_norm_ge : 1 ≤ ‖hexPair.weierstrassP (1 / 3)‖ := by
  have h := congrArg norm zetaAdd_third_sq
  rw [norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num] at h
  have := zetaAdd_third_norm_ge
  nlinarith

/-- **`(u² ℘'(1/3))² = 432 ℘(1/3)`** for `u² ℘(1/3) = 12`. -/
theorem u2dwp_sq {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    (u ^ 2 * hexPair.derivWeierstrassP (1 / 3)) ^ 2 = 432 * hexPair.weierstrassP (1 / 3) := by
  have hsq := hexPair.derivWeierstrassP_sq (1 / 3) notMem_one_third
  rw [hex_g₂, ← wp_third_cube] at hsq
  linear_combination u ^ 4 * hsq + (3 * u ^ 2 * hexPair.weierstrassP (1 / 3) ^ 2 + 36 * hexPair.weierstrassP (1 / 3)) * hu12

/-- **`‖u² ℘'(1/3)‖² ≥ 432`** for `u² ℘(1/3) = 12`. -/
theorem u2dwp_norm_sq_ge {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    432 ≤ ‖u ^ 2 * hexPair.derivWeierstrassP (1 / 3)‖ ^ 2 := by
  have h : ‖u ^ 2 * hexPair.derivWeierstrassP (1 / 3)‖ ^ 2 = 432 * ‖hexPair.weierstrassP (1 / 3)‖ := by
    rw [← norm_pow, u2dwp_sq hu12, norm_mul]; norm_num
  rw [h]
  linarith [wp_third_norm_ge]

end RVZFinal
