/-
  TDLean.Spectral.XirConstants

  ORACLE: spectral-theory/XirConstants.v

  WHAT THE ROCQ FILE PROVES. Numerical upper bounds on the constants of the quadrature error
  for `Ξ` (`IntegrandLip`, `IntegrandLip4`, `PsiXDeriv`, `PsiXDeriv3`, `ReTCTailBound`):
  `e^{−π} ≤ 0.04322`, `e^{−4π} ≤ 4·10⁻⁶` (hence `e^{−9π}`, `e^{−9π/2}` by monotonicity),
  `Ktail ≤ 5·10⁻⁶`, `Kg1 ≤ 0.136`, `Kg2 ≤ 0.564`, `MP ≤ 0.0433`, at `L = 13/8`:
  `EL ≤ 1.51`, `e^{13/8} ≥ 5.077`, truncation `Cc e^{−π e^L}/π ≤ 6·10⁻⁸` (`ET_ub`),
  `SB ≤ 0.147`, `SL ≤ 0.94`, `Mfin t (13/8)` at `t = 10, 12, 16`; at `L = 2`: `e² ≥ 7.38`,
  truncation `≤ 4·10⁻¹¹` (`ET_ub2`); the fourth-order constants `KM i` (`i ≤ 4`), `B0…B4`,
  `A0…A4`, and `M4fin 22 ≤ 2040`, `M4fin 26 ≤ 3360`.
  All 38 Rocq results are ported with their names.

  HOW. As in Rocq: every transcendental is bracketed by monotonicity of `exp` plus a
  kernel-evaluated interval enclosure `IntervalArithFun.Iexp_pt` (`decide +kernel`, exact
  arithmetic over `ℚ`, no `native_decide`) made sound by `Iexp_pt_sound`, and `π` by
  `CertifiedPi.PI_lower`/`PI_upper`. The rest is linear and product arithmetic.

  FINDINGS. All statements are true; these are kernel-checked bounds on explicit real
  constants, not floating-point claims. They concern only quadrature constants: nothing here
  is a value or sign of `Ξ`, nor about any zero. `Ktail_ub'` duplicates `Ktail_ub`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalArithFun
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.XMomentMajorant
import TDLean.Spectral.XMomentSum
import TDLean.Spectral.PsiXDeriv3
import TDLean.Spectral.IntegrandLip4
import TDLean.Spectral.ThetaDerivMajorant
import TDLean.Spectral.ThetaDeriv
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.IntegrandLip
import TDLean.Spectral.PsiXSpace
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.ReTCTailBound
import TDLean.Spectral.IntervalGint

namespace TDLean.Spectral.XirConstants

open Real
open TDLean.Spectral.IntervalArith (Itv Icontains)
open TDLean.Spectral.IntervalArithFun (Iexp_pt Iexp_pt_sound)
open TDLean.Spectral.IntervalGint (inrange inrange_ok)
open TDLean.Spectral.CertifiedPi (PI_lower PI_upper)
open TDLean.Spectral.PsiXDeriv (qt Ktail Kg1 Kg2 Ktail_nonneg Kg1_nonneg Kg2_nonneg)
open TDLean.Spectral.IntegrandLip (MP EL Tt SB SL Mfin MP_nonneg EL_pos SB_nonneg SL_nonneg)
open TDLean.Spectral.ReTCTailBound (Cc)
open TDLean.Spectral.PsiXDeriv3 (KM sl B0 B1 B2 B3 B4 B_nonneg)
open TDLean.Spectral.XMomentMajorant (Cm)
open TDLean.Spectral.IntegrandLip4 (A0 A1 A2 A3 A4 M4fin)

/-! ## A. `exp` at a rational, above and below -/

/-- ORACLE: spectral-theory/XirConstants.v : Iexp_ub. -/
theorem Iexp_ub (p m : ℕ) (q : ℚ) (H : inrange m q = true) :
    Real.exp (q : ℝ) ≤ ((Iexp_pt p m q).ihi : ℝ) := by
  obtain ⟨H1, H2⟩ := inrange_ok m q H
  exact (Iexp_pt_sound p m q H1 H2).2

/-- ORACLE: spectral-theory/XirConstants.v : Iexp_lb. -/
theorem Iexp_lb (p m : ℕ) (q : ℚ) (H : inrange m q = true) :
    ((Iexp_pt p m q).ilo : ℝ) ≤ Real.exp (q : ℝ) := by
  obtain ⟨H1, H2⟩ := inrange_ok m q H
  exact (Iexp_pt_sound p m q H1 H2).1

/-- An upper bound from a kernel-checked enclosure. -/
theorem exp_le_of_Iexp (p m : ℕ) (q b : ℚ) (H : inrange m q = true)
    (hb : (Iexp_pt p m q).ihi ≤ b) : Real.exp (q : ℝ) ≤ (b : ℝ) :=
  (Iexp_ub p m q H).trans (by exact_mod_cast hb)

/-- A lower bound from a kernel-checked enclosure. -/
theorem le_exp_of_Iexp (p m : ℕ) (q b : ℚ) (H : inrange m q = true)
    (hb : b ≤ (Iexp_pt p m q).ilo) : (b : ℝ) ≤ Real.exp (q : ℝ) :=
  (show (b : ℝ) ≤ ((Iexp_pt p m q).ilo : ℝ) by exact_mod_cast hb).trans (Iexp_lb p m q H)

theorem pi_lo : (3.14159 : ℝ) ≤ π := le_trans (by norm_num) PI_lower
theorem pi_hi : π ≤ (3.1416 : ℝ) := le_trans PI_upper (by norm_num)

/-! ## B. The sharp constants -/

/-- ORACLE: spectral-theory/XirConstants.v : exp_pi_ub. -/
theorem exp_pi_ub : Real.exp (-π) ≤ 4322 / 100000 := by
  calc Real.exp (-π) ≤ Real.exp (((-314159 / 100000 : ℚ)) : ℝ) :=
        exp_le_exp.2 (by push_cast; linarith [pi_lo])
    _ ≤ ((4322 / 100000 : ℚ) : ℝ) :=
        exp_le_of_Iexp 50 24 _ _ (by decide +kernel) (by decide +kernel)
    _ = 4322 / 100000 := by push_cast; ring

/-- ORACLE: spectral-theory/XirConstants.v : exp_4pi_ub. -/
theorem exp_4pi_ub : Real.exp (-(4 * π)) ≤ 4 / 1000000 := by
  calc Real.exp (-(4 * π)) ≤ Real.exp (((-1256636 / 100000 : ℚ)) : ℝ) :=
        exp_le_exp.2 (by push_cast; linarith [pi_lo])
    _ ≤ ((4 / 1000000 : ℚ) : ℝ) :=
        exp_le_of_Iexp 50 24 _ _ (by decide +kernel) (by decide +kernel)
    _ = 4 / 1000000 := by push_cast; ring

/-- ORACLE: spectral-theory/XirConstants.v : exp_9pi_ub. -/
theorem exp_9pi_ub : Real.exp (-(9 * π)) ≤ 4 / 1000000 :=
  le_trans (exp_le_exp.2 (by linarith [pi_pos])) exp_4pi_ub

/-- ORACLE: spectral-theory/XirConstants.v : exp_45pi_ub. -/
theorem exp_45pi_ub : Real.exp (-(9 * π / 2)) ≤ 4 / 1000000 :=
  le_trans (exp_le_exp.2 (by linarith [pi_pos])) exp_4pi_ub

/-- ORACLE: spectral-theory/XirConstants.v : Ktail_ub. -/
theorem Ktail_ub : Ktail ≤ 5 / 1000000 := by
  have hq := exp_pi_ub
  have hn := exp_45pi_ub
  have hden : 0 < 1 - qt := by unfold qt; linarith
  rw [Ktail, div_le_iff₀ hden]
  unfold qt
  nlinarith [exp_pos (-π)]

theorem exp_pos_le (x : ℝ) : 0 ≤ Real.exp x := (exp_pos x).le

/-- ORACLE: spectral-theory/XirConstants.v : Kg1_ub. -/
theorem Kg1_ub : Kg1 ≤ 136 / 1000 := by
  have e1 := exp_pi_ub; have e4 := exp_4pi_ub; have kt := Ktail_ub
  have W1 : π * Real.exp (-π) ≤ 3.1416 * (4322 / 100000) :=
    mul_le_mul pi_hi e1 (exp_pos_le _) (by norm_num)
  have W2 : 4 * π * Real.exp (-(4 * π)) ≤ 4 * 3.1416 * (4 / 1000000) :=
    mul_le_mul (by linarith [pi_hi]) e4 (exp_pos_le _) (by norm_num)
  unfold Kg1; norm_num at W1 W2 ⊢; linarith

/-- ORACLE: spectral-theory/XirConstants.v : Kg2_ub. -/
theorem Kg2_ub : Kg2 ≤ 564 / 1000 := by
  have e1 := exp_pi_ub; have e4 := exp_4pi_ub; have kt := Ktail_ub
  have hp := pi_hi; have hp0 := pi_pos
  have HP2 : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ hp0.le hp 2
  have V1 : (π ^ 2 + π) * Real.exp (-π) ≤ (3.1416 ^ 2 + 3.1416) * (4322 / 100000) :=
    mul_le_mul (by linarith) e1 (exp_pos_le _) (by norm_num)
  have V2 : (16 * π ^ 2 + 4 * π) * Real.exp (-(4 * π))
      ≤ (16 * 3.1416 ^ 2 + 4 * 3.1416) * (4 / 1000000) :=
    mul_le_mul (by linarith) e4 (exp_pos_le _) (by norm_num)
  unfold Kg2; norm_num at V1 V2 ⊢; linarith

/-- ORACLE: spectral-theory/XirConstants.v : MP_ub. -/
theorem MP_ub : MP ≤ 433 / 10000 := by
  have := exp_pi_ub; have := exp_4pi_ub; have := exp_9pi_ub
  unfold MP; linarith

/-! ## C. `L = 13/8`: the growth factor and the truncation -/

/-- ORACLE: spectral-theory/XirConstants.v : EL_ub. -/
theorem EL_ub : EL (13 / 8) ≤ 151 / 100 := by
  have E : (4⁻¹ * (13 / 8) : ℝ) = ((13 / 32 : ℚ) : ℝ) := by push_cast; norm_num
  rw [EL, E]
  calc Real.exp ((13 / 32 : ℚ) : ℝ) ≤ ((151 / 100 : ℚ) : ℝ) :=
        exp_le_of_Iexp 40 20 _ _ (by decide +kernel) (by decide +kernel)
    _ = 151 / 100 := by push_cast; ring

/-- ORACLE: spectral-theory/XirConstants.v : expL_lb. -/
theorem expL_lb : 5077 / 1000 ≤ Real.exp (13 / 8) := by
  have E : (13 / 8 : ℝ) = ((13 / 8 : ℚ) : ℝ) := by push_cast; ring
  rw [E]
  calc (5077 / 1000 : ℝ) = ((5077 / 1000 : ℚ) : ℝ) := by push_cast; ring
    _ ≤ _ := le_exp_of_Iexp 40 20 _ _ (by decide +kernel) (by decide +kernel)

/-- `e^{−π} ≤ 1/8`, so `Cc = (1 − e^{−π})⁻¹ ≤ 8/7`. -/
theorem Cc_le : 0 < Cc ∧ Cc ≤ 8 / 7 := by
  have e1 := exp_pi_ub
  have hd : 0 < 1 - Real.exp (-π) := by linarith
  refine ⟨inv_pos.2 hd, ?_⟩
  rw [Cc, inv_le_comm₀ hd (by norm_num)]
  linarith

/-- The common tail of `ET_ub`, `ET_ub2`: `Cc · e^{−x}/π ≤ (8/7)·b/3` from `e^{−x} ≤ b`. -/
theorem ET_of (x b : ℝ) (hb : Real.exp (-x) ≤ b) :
    Cc * Real.exp (-x) / π ≤ 8 / 7 * b / 3 := by
  obtain ⟨hc0, hc⟩ := Cc_le
  have hp := pi_lo
  have hb0 : 0 ≤ b := (exp_pos_le _).trans hb
  have h1 : Cc * Real.exp (-x) ≤ 8 / 7 * b := mul_le_mul hc hb (exp_pos_le _) (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  have h2 : 8 / 7 * b / 3 * 3 ≤ 8 / 7 * b / 3 * π :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- ORACLE: spectral-theory/XirConstants.v : ET_ub. -/
theorem ET_ub : Cc * Real.exp (-(π * Real.exp (13 / 8))) / π ≤ 6 / 100000000 := by
  have HE := expL_lb
  have Harg : 1594 / 100 ≤ π * Real.exp (13 / 8) := by
    have := mul_le_mul pi_lo HE (by norm_num) pi_pos.le
    norm_num at this ⊢; linarith
  have Hnum : Real.exp (-(π * Real.exp (13 / 8))) ≤ 13 / 100000000 := by
    calc Real.exp (-(π * Real.exp (13 / 8))) ≤ Real.exp (((-1594 / 100 : ℚ)) : ℝ) :=
          exp_le_exp.2 (by push_cast; linarith)
      _ ≤ ((13 / 100000000 : ℚ) : ℝ) :=
          exp_le_of_Iexp 40 24 _ _ (by decide +kernel) (by decide +kernel)
      _ = 13 / 100000000 := by push_cast; ring
  have := ET_of _ _ Hnum
  linarith

/-! ## D. `Mfin` at the bracket endpoints -/

/-- ORACLE: spectral-theory/XirConstants.v : Tt_val. -/
theorem Tt_val (t : ℝ) (Ht : 0 ≤ t) : Tt t = t / 2 := by rw [Tt, abs_of_nonneg Ht]

/-- ORACLE: spectral-theory/XirConstants.v : SB_ub. -/
theorem SB_ub : SB (13 / 8) ≤ 147 / 1000 := by
  have := Kg1_ub; have := MP_ub
  unfold SB; linarith

/-- ORACLE: spectral-theory/XirConstants.v : SL_ub. -/
theorem SL_ub : SL (13 / 8) ≤ 94 / 100 := by
  have k1 := Kg1_ub; have k2 := Kg2_ub; have el := EL_ub; have sb := SB_ub
  have n1 := Kg1_nonneg; have n2 := Kg2_nonneg; have ep := EL_pos (13 / 8)
  have P1 : Kg1 * (4⁻¹ * EL (13 / 8)) ≤ 136 / 1000 * (4⁻¹ * (151 / 100)) :=
    mul_le_mul k1 (by linarith) (by positivity) (by norm_num)
  have P2 : EL (13 / 8) * Kg2 ≤ 151 / 100 * (564 / 1000) :=
    mul_le_mul el k2 n2 (by norm_num)
  unfold SL; norm_num at P1 P2 ⊢; linarith

/-! ## `L = 2`, for the second zero's bracket -/

/-- ORACLE: spectral-theory/XirConstants.v : expL2_lb. -/
theorem expL2_lb : 738 / 100 ≤ Real.exp 2 := by
  have E : (2 : ℝ) = ((2 : ℚ) : ℝ) := by push_cast; ring
  rw [E]
  calc (738 / 100 : ℝ) = ((738 / 100 : ℚ) : ℝ) := by push_cast; ring
    _ ≤ _ := le_exp_of_Iexp 50 24 _ _ (by decide +kernel) (by decide +kernel)

/-- ORACLE: spectral-theory/XirConstants.v : ET_ub2. -/
theorem ET_ub2 : Cc * Real.exp (-(π * Real.exp 2)) / π ≤ 4 / 100000000000 := by
  have HE := expL2_lb
  have Harg : 2318 / 100 ≤ π * Real.exp 2 := by
    have := mul_le_mul pi_lo HE (by norm_num) pi_pos.le
    norm_num at this ⊢; linarith
  have Hnum : Real.exp (-(π * Real.exp 2)) ≤ 9 / 100000000000 := by
    calc Real.exp (-(π * Real.exp 2)) ≤ Real.exp (((-2318 / 100 : ℚ)) : ℝ) :=
          exp_le_exp.2 (by push_cast; linarith)
      _ ≤ ((9 / 100000000000 : ℚ) : ℝ) :=
          exp_le_of_Iexp 60 28 _ _ (by decide +kernel) (by decide +kernel)
      _ = 9 / 100000000000 := by push_cast; ring
  have := ET_of _ _ Hnum
  linarith

/-- `Mfin t (13/8)` for `t ≥ 0`, bounded through `SB`, `SL`, `MP`. -/
theorem Mfin_le (t : ℝ) (ht : 0 ≤ t) :
    Mfin t (13 / 8) ≤ (147 / 1000 * (t / 2) + 94 / 100)
      + (433 / 10000 * ((t / 2) * (t / 2)) + (t / 2) * (147 / 1000)) := by
  have sb := SB_ub; have sl := SL_ub; have mp := MP_ub
  have T0 : 0 ≤ t / 2 := by linarith
  have Q1 : SB (13 / 8) * (t / 2) ≤ 147 / 1000 * (t / 2) := mul_le_mul_of_nonneg_right sb T0
  have Q2 : MP * ((t / 2) * (t / 2)) ≤ 433 / 10000 * ((t / 2) * (t / 2)) :=
    mul_le_mul_of_nonneg_right mp (by positivity)
  have Q3 : (t / 2) * SB (13 / 8) ≤ (t / 2) * (147 / 1000) := mul_le_mul_of_nonneg_left sb T0
  rw [Mfin, Tt_val t ht]; linarith

/-- ORACLE: spectral-theory/XirConstants.v : Mfin_10. -/
theorem Mfin_10 : Mfin 10 (13 / 8) ≤ 7 / 2 := by
  have := Mfin_le 10 (by norm_num); norm_num at this ⊢; linarith

/-- ORACLE: spectral-theory/XirConstants.v : Mfin_12. -/
theorem Mfin_12 : Mfin 12 (13 / 8) ≤ 43 / 10 := by
  have := Mfin_le 12 (by norm_num); norm_num at this ⊢; linarith

/-- ORACLE: spectral-theory/XirConstants.v : Mfin_16. -/
theorem Mfin_16 : Mfin 16 (13 / 8) ≤ 61 / 10 := by
  have := Mfin_le 16 (by norm_num); norm_num at this ⊢; linarith

/-! ## The fourth-order constants -/

/-- ORACLE: spectral-theory/XirConstants.v : exp_slk3_ub. -/
theorem exp_slk3_ub : Real.exp (100⁻¹) ≤ 102 / 100 := by
  have E : (100⁻¹ : ℝ) = ((1 / 100 : ℚ) : ℝ) := by push_cast; norm_num
  rw [E]
  calc Real.exp ((1 / 100 : ℚ) : ℝ) ≤ ((102 / 100 : ℚ) : ℝ) :=
        exp_le_of_Iexp 40 12 _ _ (by decide +kernel) (by decide +kernel)
    _ = 102 / 100 := by push_cast; ring

/-- ORACLE: spectral-theory/XirConstants.v : exp_slk4_ub. -/
theorem exp_slk4_ub : Real.exp (2⁻¹) ≤ 166 / 100 := by
  have E : (2⁻¹ : ℝ) = ((1 / 2 : ℚ) : ℝ) := by push_cast; norm_num
  rw [E]
  calc Real.exp ((1 / 2 : ℚ) : ℝ) ≤ ((166 / 100 : ℚ) : ℝ) :=
        exp_le_of_Iexp 40 12 _ _ (by decide +kernel) (by decide +kernel)
    _ = 166 / 100 := by push_cast; ring

/-- ORACLE: spectral-theory/XirConstants.v : Ktail_ub'. (Duplicate of `Ktail_ub`.) -/
theorem Ktail_ub' : Ktail ≤ 5 / 1000000 := Ktail_ub

/-- ORACLE: spectral-theory/XirConstants.v : PIpow_ub. -/
theorem PIpow_ub : π * π ≤ 98697 / 10000 ∧ π * (π * π) ≤ 31007 / 1000
    ∧ π * (π * (π * π)) ≤ 97412 / 1000 := by
  have hu := PI_upper
  have h0 := pi_pos
  have Q2 : π * π ≤ 98697 / 10000 := by nlinarith
  have Q3 : π * (π * π) ≤ 31007 / 1000 := by
    have := mul_le_mul hu Q2 (by positivity) (by norm_num); nlinarith
  have Q4 : π * (π * (π * π)) ≤ 97412 / 1000 := by
    have := mul_le_mul hu Q3 (by positivity) (by norm_num); nlinarith
  exact ⟨Q2, Q3, Q4⟩

/-- ORACLE: spectral-theory/XirConstants.v : prod3_le. -/
theorem prod3_le (a b c A B C : ℝ) (Ha : 0 ≤ a) (Hb : 0 ≤ b) (Hc : 0 ≤ c) (HA : a ≤ A)
    (HB : b ≤ B) (HC : c ≤ C) : a * b * c ≤ A * B * C :=
  mul_le_mul (mul_le_mul HA HB Hb (Ha.trans HA)) HC Hc
    (mul_nonneg (Ha.trans HA) (Hb.trans HB))

/-- ORACLE: spectral-theory/XirConstants.v : prod2_le. -/
theorem prod2_le (a b A B : ℝ) (Ha : 0 ≤ a) (Hb : 0 ≤ b) (HA : a ≤ A) (HB : b ≤ B) :
    a * b ≤ A * B :=
  mul_le_mul HA HB Hb (Ha.trans HA)

theorem sl_0 : sl 0 = 0 := rfl
theorem sl_1 : sl 1 = 0 := rfl
theorem sl_2 : sl 2 = 0 := rfl
theorem sl_3 : sl 3 = 1 / 100 := rfl
theorem sl_4 : sl 4 = 1 / 2 := rfl

/-- ORACLE: spectral-theory/XirConstants.v : KM0_ub. -/
theorem KM0_ub : KM 0 ≤ 4323 / 100000 := by
  have := exp_pi_ub; have := exp_4pi_ub; have := Ktail_ub
  simp only [KM, sl_0, pow_zero, one_mul, Real.exp_zero, mul_one]
  simp only [Cm]; linarith

/-- ORACLE: spectral-theory/XirConstants.v : KM1_ub. -/
theorem KM1_ub : KM 1 ≤ 1359 / 10000 := by
  have e1 := exp_pi_ub; have e4 := exp_4pi_ub; have := Ktail_ub
  have W1 : π * Real.exp (-π) ≤ 3.1416 * (4322 / 100000) :=
    mul_le_mul pi_hi e1 (exp_pos_le _) (by norm_num)
  have W2 : 4 * π * Real.exp (-(4 * π)) ≤ 4 * 3.1416 * (4 / 1000000) :=
    mul_le_mul (by linarith [pi_hi]) e4 (exp_pos_le _) (by norm_num)
  simp only [KM, sl_1, pow_one, Real.exp_zero, mul_one]
  simp only [Cm]; norm_num at W1 W2 ⊢; linarith

/-- ORACLE: spectral-theory/XirConstants.v : KM2_ub. -/
theorem KM2_ub : KM 2 ≤ 4273 / 10000 := by
  have e1 := exp_pi_ub; have e4 := exp_4pi_ub; have := Ktail_ub
  obtain ⟨Q2, -, -⟩ := PIpow_ub
  have W1 : π * π * Real.exp (-π) ≤ 98697 / 10000 * (4322 / 100000) :=
    mul_le_mul Q2 e1 (exp_pos_le _) (by norm_num)
  have W2 : 16 * (π * π) * Real.exp (-(4 * π)) ≤ 16 * (98697 / 10000) * (4 / 1000000) :=
    mul_le_mul (by linarith) e4 (exp_pos_le _) (by norm_num)
  simp only [KM, sl_2, Real.exp_zero, mul_one]
  simp only [Cm]
  have : (4 * π) ^ 2 = 16 * (π * π) := by ring
  rw [this, sq]; norm_num at W1 W2 ⊢; linarith

/-- ORACLE: spectral-theory/XirConstants.v : KM3_ub. -/
theorem KM3_ub : KM 3 ≤ 1376 / 1000 := by
  have e1 := exp_pi_ub; have e4 := exp_4pi_ub; have := Ktail_ub; have es := exp_slk3_ub
  obtain ⟨-, Q3, -⟩ := PIpow_ub
  have h0 := pi_pos
  have T1 : π * (π * π) * Real.exp (-π) * Real.exp (100⁻¹)
      ≤ 31007 / 1000 * (4322 / 100000) * (102 / 100) :=
    prod3_le _ _ _ _ _ _ (by positivity) (exp_pos_le _) (exp_pos_le _) Q3 e1 es
  have T2 : 64 * (π * (π * π)) * Real.exp (-(4 * π)) ≤ 64 * (31007 / 1000) * (4 / 1000000) :=
    prod2_le _ _ _ _ (by positivity) (exp_pos_le _) (by linarith) e4
  simp only [KM, sl_3]
  simp only [Cm]
  have E1 : π ^ 3 = π * (π * π) := by ring
  have E2 : (4 * π) ^ 3 = 64 * (π * (π * π)) := by ring
  rw [E1, E2, show (1 / 100 : ℝ) = 100⁻¹ by norm_num]; norm_num at T1 T2 ⊢; linarith

/-- ORACLE: spectral-theory/XirConstants.v : KM4_ub. -/
theorem KM4_ub : KM 4 ≤ 712 / 100 := by
  have e1 := exp_pi_ub; have e4 := exp_4pi_ub; have := Ktail_ub; have es := exp_slk4_ub
  obtain ⟨-, -, Q4⟩ := PIpow_ub
  have h0 := pi_pos
  have T1 : π * (π * (π * π)) * Real.exp (-π) * Real.exp (2⁻¹)
      ≤ 97412 / 1000 * (4322 / 100000) * (166 / 100) :=
    prod3_le _ _ _ _ _ _ (by positivity) (exp_pos_le _) (exp_pos_le _) Q4 e1 es
  have T2 : 256 * (π * (π * (π * π))) * Real.exp (-(4 * π))
      ≤ 256 * (97412 / 1000) * (4 / 1000000) :=
    prod2_le _ _ _ _ (by positivity) (exp_pos_le _) (by linarith) e4
  simp only [KM, sl_4]
  simp only [Cm]
  have E1 : π ^ 4 = π * (π * (π * π)) := by ring
  have E2 : (4 * π) ^ 4 = 256 * (π * (π * (π * π))) := by ring
  rw [E1, E2, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]; norm_num at T1 T2 ⊢; linarith

/-- ORACLE: spectral-theory/XirConstants.v : B_ub. -/
theorem B_ub : B0 ≤ 4323 / 100000 ∧ B1 ≤ 1359 / 10000 ∧ B2 ≤ 5632 / 10000
    ∧ B3 ≤ 2794 / 1000 ∧ B4 ≤ 1851 / 100 := by
  have := KM0_ub; have := KM1_ub; have := KM2_ub; have := KM3_ub; have := KM4_ub
  simp only [B0, B1, B2, B3, B4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- ORACLE: spectral-theory/XirConstants.v : A_ub. -/
theorem A_ub : A0 ≤ 4323 / 100000 ∧ A1 ≤ 1468 / 10000 ∧ A2 ≤ 6339 / 10000
    ∧ A3 ≤ 3243 / 1000 ∧ A4 ≤ 2153 / 100 := by
  obtain ⟨H0, H1, H2, H3, H4⟩ := B_ub
  simp only [A0, A1, A2, A3, A4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- ORACLE: spectral-theory/XirConstants.v : Tt_val22. -/
theorem Tt_val22 : Tt 22 = 11 := by rw [Tt_val 22 (by norm_num)]; norm_num

/-- ORACLE: spectral-theory/XirConstants.v : Tt_val26. -/
theorem Tt_val26 : Tt 26 = 13 := by rw [Tt_val 26 (by norm_num)]; norm_num

/-- ORACLE: spectral-theory/XirConstants.v : M4fin_26. -/
theorem M4fin_26 : M4fin 26 ≤ 3360 := by
  obtain ⟨H0, H1, H2, H3, H4⟩ := A_ub
  rw [M4fin, Tt_val26]; norm_num; linarith

/-- ORACLE: spectral-theory/XirConstants.v : M4fin_22. -/
theorem M4fin_22 : M4fin 22 ≤ 2040 := by
  obtain ⟨H0, H1, H2, H3, H4⟩ := A_ub
  rw [M4fin, Tt_val22]; norm_num; linarith

end TDLean.Spectral.XirConstants
