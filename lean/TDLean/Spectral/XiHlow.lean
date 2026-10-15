/-
  TDLean.Spectral.XiHlow

  ORACLE: spectral-theory/XiHlow.v

  WHAT THE ROCQ FILE PROVES. From `XiC z = ½ + ½ z (z − 1)(TC z + TC (1 − z))`
  (`XiGrowthBound.XiC_factored`):
    `‖XiC z − ½‖ ≤ ½ ‖z‖ (‖z‖ + 1)(‖TC z‖ + ‖TC (1 − z)‖)`             (`XiC_dev_bound`);
  `3 < π` (`PI_gt_3`); `Tgb 2 < ¼` (`Tgb_2_lt_quarter`, from `1 + x < eˣ` only, via
  `Tgb 2 ≤ (4/3)(1/3)(4/15) = 16/135`); hence `XiC` has no zero in the closed unit disk
  (`xi_no_zero_unit_disk`), every zero has `‖z‖ ≥ 1` (`xi_zero_mod_ge1`), and so does every
  term of a sequence of zeros (`xi_enum_mod_ge1`). All 6 Rocq results are ported with their
  names (`Tgb` is `XiGrowthBound.Tgb`, `TC` is `ThetaTailEntire.TC`).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `XiC = TDLean.FE.xi` (`RiemannXiEntire.XiC_eq_xi`): `xi_zero_norm_ge1` for `ξ`;
    `zetaCont_zero_norm_ge1`: every zero of `ζ` (`TDLean.Zeta.zetaCont`) in `0 < Re z < 1`
    has `‖z‖ ≥ 1` (via `RiemannHypothesisXi.XiC_eq_zero_iff_zetaCont`).
  * `no_zero_of_Tgb`: the method as a lemma: `R (R + 1) Tgb (R + 1) < ½` excludes zeros in
    `‖z‖ ≤ R`. `Tgb_3_lt` (`Tgb 3 ≤ 512/7569 < 1/12`, from `1 + x + x²/2 ≤ eˣ`) gives
    `xi_no_zero_disk_two` / `xi_zero_norm_gt_two`: no zero of `ξ` in `‖z‖ ≤ 2`.

  FINDINGS. True as stated; nothing vacuous; the only numerics are kernel-checked
  inequalities. The header's "Tgb 2 = 0.0324", "works up to R ≈ 3.4, fails by 4" and "first
  zero at |z| = 14.13" are comments, not results (here `R = 2` is proved; nothing about
  where the zeros are beyond `‖z‖ > 2` and `0 < Re z < 1`). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiGrowthBound
import TDLean.Spectral.RiemannHypothesisXi

namespace TDLean.Spectral.XiHlow

open Real
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.ThetaTailEntire (TC)
open TDLean.Spectral.MellinTail (T)
open TDLean.Spectral.XiGrowthBound (Tgb XiC_factored TC_mod_le T_le_Tgb)

/-! ## A. How far `XiC` can stray from `½` -/

/-- ORACLE: spectral-theory/XiHlow.v : XiC_dev_bound.
`‖XiC z − ½‖ ≤ ½ (‖z‖ (‖z‖ + 1)) (‖TC z‖ + ‖TC (1 − z)‖)`. -/
theorem XiC_dev_bound (z : ℂ) :
    ‖XiC z - ((2⁻¹ : ℝ) : ℂ)‖ ≤ 2⁻¹ * (‖z‖ * (‖z‖ + 1)) * (‖TC z‖ + ‖TC (1 - z)‖) := by
  rw [XiC_factored, add_sub_cancel_left, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have h1 : ‖z - 1‖ ≤ ‖z‖ + 1 := (norm_sub_le _ _).trans (by rw [norm_one])
  have h2 : ‖TC z + TC (1 - z)‖ ≤ ‖TC z‖ + ‖TC (1 - z)‖ := norm_add_le _ _
  have h3 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have := norm_nonneg z
  nlinarith

/-! ## B. `Tgb 2` is small -/

/-- ORACLE: spectral-theory/XiHlow.v : PI_gt_3. -/
theorem PI_gt_3 : 3 < π := Real.pi_gt_three

/-- `(1 − e^{−π})⁻¹ ≤ 4/3`. -/
theorem factor_A_le : (1 - Real.exp (-π))⁻¹ ≤ 4 / 3 := by
  have h := Real.add_one_le_exp π
  have hp := Real.pi_gt_three
  have he : Real.exp (-π) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem factor_A_pos : 0 < (1 - Real.exp (-π))⁻¹ := by
  have : Real.exp (-π) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  exact inv_pos.2 (by linarith)

/-- `Tgb 2 ≤ 16/135`. -/
theorem Tgb_2_le : Tgb 2 ≤ 16 / 135 := by
  have hp := Real.pi_gt_three
  have hp0 := Real.pi_pos
  unfold Tgb
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hB : 2 / π * Real.exp (-1) ≤ 1 / 3 := by
    have h1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : 2 / π ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp.le
    calc 2 / π * Real.exp (-1) ≤ 2 / 3 * (1 / 2) :=
          mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
      _ = 1 / 3 := by norm_num
  have hC : Real.exp (-(π / 2)) / (π / 2) ≤ 4 / 15 := by
    have h1 : Real.exp (-(π / 2)) ≤ 2 / 5 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (π / 2)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hB0 : 0 ≤ 2 / π * Real.exp (-1) := by positivity
  have hC0 : 0 ≤ Real.exp (-(π / 2)) / (π / 2) := by positivity
  calc (1 - Real.exp (-π))⁻¹ * (2 / π * Real.exp (-1)) * (Real.exp (-(π / 2)) / (π / 2))
      ≤ 4 / 3 * (1 / 3) * (4 / 15) :=
        mul_le_mul (mul_le_mul factor_A_le hB hB0 (by norm_num)) hC hC0 (by norm_num)
    _ = 16 / 135 := by norm_num

/-- ORACLE: spectral-theory/XiHlow.v : Tgb_2_lt_quarter. `Tgb 2 < ¼` (via `≤ 16/135`). -/
theorem Tgb_2_lt_quarter : Tgb 2 < 1 / 4 := Tgb_2_le.trans_lt (by norm_num)

/-! ## C. No zero in a disk -/

/-- **Beyond Rocq.** The method: if `R ≥ 0` and `R (R + 1) Tgb (R + 1) < ½`, `XiC` has no
zero in `‖z‖ ≤ R`. -/
theorem no_zero_of_Tgb (R : ℝ) (hR : 0 ≤ R) (hT : R * (R + 1) * Tgb (R + 1) < 1 / 2)
    (z : ℂ) (hz : ‖z‖ ≤ R) : XiC z ≠ 0 := by
  intro hc
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hTB : T (R + 1) ≤ Tgb (R + 1) := T_le_Tgb _ (by linarith)
  have HA : ‖TC z‖ ≤ Tgb (R + 1) :=
    (TC_mod_le z).trans ((TGrowthBound.T_mono _ _ (by
      linarith [le_abs_self z.re])).trans hTB)
  have HB : ‖TC (1 - z)‖ ≤ Tgb (R + 1) := by
    refine (TC_mod_le _).trans ((TGrowthBound.T_mono _ _ ?_).trans hTB)
    simp only [Complex.sub_re, Complex.one_re]; linarith [neg_abs_le z.re]
  have Hdev := XiC_dev_bound z
  rw [hc, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at Hdev
  have h0 := norm_nonneg z
  have hzz : ‖z‖ * (‖z‖ + 1) ≤ R * (R + 1) := mul_le_mul hz (by linarith) (by linarith) hR
  have hS : ‖TC z‖ + ‖TC (1 - z)‖ ≤ 2 * Tgb (R + 1) := by linarith
  have hS0 : 0 ≤ ‖TC z‖ + ‖TC (1 - z)‖ := by positivity
  have := mul_le_mul hzz hS hS0 (by positivity)
  nlinarith

/-- ORACLE: spectral-theory/XiHlow.v : xi_no_zero_unit_disk. `XiC z ≠ 0` for `‖z‖ ≤ 1`. -/
theorem xi_no_zero_unit_disk (z : ℂ) (hz : ‖z‖ ≤ 1) : XiC z ≠ 0 :=
  no_zero_of_Tgb 1 zero_le_one (by norm_num; linarith [Tgb_2_lt_quarter]) z hz

/-! ## D. Hlow -/

/-- ORACLE: spectral-theory/XiHlow.v : xi_zero_mod_ge1. Every zero of `XiC` has `‖z‖ ≥ 1`. -/
theorem xi_zero_mod_ge1 (z : ℂ) (hc : XiC z = 0) : 1 ≤ ‖z‖ := by
  by_contra h
  exact xi_no_zero_unit_disk z (not_le.1 h).le hc

/-- ORACLE: spectral-theory/XiHlow.v : xi_enum_mod_ge1. -/
theorem xi_enum_mod_ge1 (rho : ℕ → ℂ) (H : ∀ n, XiC (rho n) = 0) (n : ℕ) : 1 ≤ ‖rho n‖ :=
  xi_zero_mod_ge1 (rho n) (H n)

/-- **Beyond Rocq.** Every zero of Riemann's `ξ` (`TDLean.FE.xi`) has `‖z‖ ≥ 1`. -/
theorem xi_zero_norm_ge1 (z : ℂ) (hz : TDLean.FE.xi z = 0) : 1 ≤ ‖z‖ :=
  xi_zero_mod_ge1 z (by rw [RiemannXiEntire.XiC_eq_xi]; exact hz)

/-- **Beyond Rocq.** Every zero of `ζ` (`TDLean.Zeta.zetaCont`) in `0 < Re z < 1` has
`‖z‖ ≥ 1`. -/
theorem zetaCont_zero_norm_ge1 (z : ℂ) (hz : TDLean.Zeta.zetaCont z = 0) (h0 : 0 < z.re)
    (h1 : z.re < 1) : 1 ≤ ‖z‖ := by
  have hne : z ≠ 1 := by rintro rfl; simp at h1
  exact xi_zero_mod_ge1 z ((RiemannHypothesisXi.XiC_eq_zero_iff_zetaCont h0 hne).2 hz)

/-! ## E. Beyond Rocq: radius 2 -/

/-- **Beyond Rocq.** `Tgb 3 ≤ 512/7569` (from `1 + x + x²/2 ≤ eˣ`). -/
theorem Tgb_3_le : Tgb 3 ≤ 512 / 7569 := by
  have hp := Real.pi_gt_three
  have hp0 := Real.pi_pos
  unfold Tgb
  have hq : (3 / 2 : ℝ) + 1 + (3 / 2) ^ 2 / 2 ≤ Real.exp (3 / 2) :=
    by linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hR : (3 / π) ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one hp0]; linarith) (by norm_num)
  have hR0 : 0 ≤ (3 / π) ^ ((3 : ℝ) / 2) := by positivity
  have hE : Real.exp (-(3 / 2)) ≤ 8 / 29 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hB : (3 / π) ^ ((3 : ℝ) / 2) * Real.exp (-(3 / 2)) ≤ 8 / 29 := by
    calc _ ≤ 1 * (8 / 29) := mul_le_mul hR hE (Real.exp_pos _).le (by norm_num)
      _ = 8 / 29 := by norm_num
  have hC : Real.exp (-(π / 2)) / (π / 2) ≤ 16 / 87 := by
    have h1 : Real.exp (-(π / 2)) ≤ 8 / 29 := by
      refine le_trans (Real.exp_le_exp.2 (by linarith)) hE
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hB0 : 0 ≤ (3 / π) ^ ((3 : ℝ) / 2) * Real.exp (-(3 / 2)) := by positivity
  have hC0 : 0 ≤ Real.exp (-(π / 2)) / (π / 2) := by positivity
  calc (1 - Real.exp (-π))⁻¹ * ((3 / π) ^ ((3 : ℝ) / 2) * Real.exp (-(3 / 2)))
        * (Real.exp (-(π / 2)) / (π / 2))
      ≤ 4 / 3 * (8 / 29) * (16 / 87) :=
        mul_le_mul (mul_le_mul factor_A_le hB hB0 (by norm_num)) hC hC0 (by norm_num)
    _ = 512 / 7569 := by norm_num

/-- **Beyond Rocq.** `XiC` (`= ξ`) has no zero in the closed disk `‖z‖ ≤ 2`. -/
theorem xi_no_zero_disk_two (z : ℂ) (hz : ‖z‖ ≤ 2) : XiC z ≠ 0 :=
  no_zero_of_Tgb 2 (by norm_num) (by
    have := Tgb_3_le
    rw [show (2 : ℝ) + 1 = 3 by norm_num]; linarith) z hz

/-- **Beyond Rocq.** Every zero of `ξ` (`TDLean.FE.xi`) has `‖z‖ > 2`. -/
theorem xi_zero_norm_gt_two (z : ℂ) (hz : TDLean.FE.xi z = 0) : 2 < ‖z‖ := by
  by_contra h
  exact xi_no_zero_disk_two z (not_lt.1 h) (by rw [RiemannXiEntire.XiC_eq_xi]; exact hz)

end TDLean.Spectral.XiHlow
