/-
  TDLean.Spectral.XiBubBound

  ORACLE: spectral-theory/XiBubBound.v

  WHAT THE ROCQ FILE PROVES. The loss `−LBexp rr del K` of `XiProdLower`'s minimum-modulus
  estimate is `O(r (log r)²)`:
  * `Bub s = Lxi (8s + 8)/log 3` majorises `Bxi s` for `s ≥ 0` (`Bxi_le_Bub`, from
    `XiHgrow.ln4XiM_bound`), is monotone (`Bub_mono`, from `Lxi_mono`) and
    `Bub (80r) ≤ log M0 + 8 log r + 2592 r log r` for `r ≥ 648` (`Bub_le`);
  * `K_le_log`: `2^K < 80 r`, `r ≥ 80` ⇒ `K ≤ 4 log r`;
  * `lnBxi_le`: `log (Bxi (80 r) + 1) ≤ 3 log r` for `r ≥ Rbase = 2700 + |log M0|`;
  * **`negLBexp_bound`**: under the circle hypotheses of `XiProdLower`
    (`2r ≤ rr ≤ 4r`, `r/(Bxi(80r)+1) ≤ del ≤ r`, `10 rr ≤ 2^K < 20 rr`),
    `−LBexp rr del K ≤ Cu · r (log r)²`, `Cu = 5|log M0| + 13000 + 60 agrow`.
  Also `ln3_pos'`, `Bxi_nonneg`, `Cb_le_Rbase` and the definitions `Bub`, `Cb`, `Rbase`, `Cu`.
  All 9 results and 4 definitions are ported with their names.

  TRANSCRIPTION FINDING. Rocq's `Bxi_nonneg` is for every real `s`, true there only because
  Rocq's `Rpower` is positive for a non-positive base. With mathlib's `rpow`
  (`XiGrowthBound.Tgb`) it is FALSE: `Bxi_nonneg_false` gives `s` with `Bxi s < 0`
  (`XiM` takes the value `1/8` on `[−3, −2]`, between `XiM (−3) < 0` and `XiM (−2) = 1/2`).
  It is ported for `s ≥ −1` (`Bxi_nonneg`), which covers every use (`s = 80r`, `s = 2^K`).

  BEYOND ROCQ.
  * `hadProd_lower_circle`: for every enumeration `ρ` of ξ's zeros (`ZeroEnum ρ`) and
    `r ≥ Rbase`, there is a circle `‖w‖ = rr ∈ [2r, 4r]` on which
    `exp (−Cu r (log r)²) ≤ ‖hadProd ρ w‖` (`hadProd ρ = ∏' Efac · ρₙ`, the canonical product).
  * `Cu_rln2_isLittleO`: `Cu r (log r)² = o(r²)`; `SubQuad_Cu_rln2` (`RSubQuad.SubQuad`).

  FINDINGS. Apart from `Bxi_nonneg` (above) all true as stated, none vacuous: the hypotheses of
  `negLBexp_bound` are jointly satisfiable (`XiProdLower.xi_prod_lower_circle`; used in
  `hadProd_lower_circle`). The constants are crude. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.XiProdLower
import TDLean.Spectral.XiLxiMajor
import TDLean.Spectral.XiLnBound
import TDLean.Spectral.RSubQuad
import TDLean.Spectral.CDyadicSum2

namespace TDLean.Spectral.XiBubBound

open Real Filter Topology
open TDLean.Spectral.XiZeroCount (XiM)
open TDLean.Spectral.XiGrowthBound (Tgb)
open TDLean.Spectral.XiZeroDensity (Bxi)
open TDLean.Spectral.XiHgrow (M0 agrow agrow_nonneg)
open TDLean.Spectral.XiLnBound (Lxi)
open TDLean.Spectral.XiLxiMajor (ln3_ge1 ln_ge1 ln_scal_le)
open TDLean.Spectral.CDyadicSum2 (Aser Aser_closed)
open TDLean.Spectral.XiProdLower (LBexp)

/-! ## A. `Bxi`, bounded at every real argument -/

/-- ORACLE: spectral-theory/XiBubBound.v : Bub. `Lxi (8s + 8)/log 3`. -/
noncomputable def Bub (s : ℝ) : ℝ := Lxi (8 * s + 8) / Real.log 3

/-- ORACLE: spectral-theory/XiBubBound.v : ln3_pos'. -/
theorem ln3_pos' : 0 < Real.log 3 := by linarith [ln3_ge1]

/-- ORACLE: spectral-theory/XiBubBound.v : Bxi_le_Bub. `Bxi s ≤ Bub s` for `s ≥ 0`. -/
theorem Bxi_le_Bub (s : ℝ) (hs : 0 ≤ s) : Bxi s ≤ Bub s := by
  unfold Bxi Bub
  apply div_le_div_of_nonneg_right _ ln3_pos'.le
  rw [XiLnBound.XiM_eq, show 8 * (s + 1) + 1 = 8 * s + 9 by ring]
  have h := XiHgrow.ln4XiM_bound (8 * s + 9) (by linarith)
  unfold Lxi
  rw [show 8 * s + 8 + 1 = 8 * s + 9 by ring]
  exact h

/-- ORACLE: spectral-theory/XiBubBound.v : Bxi_nonneg.
`0 ≤ Bxi s`, here for `s ≥ −1` (Rocq: every `s`, false with `rpow`: `Bxi_nonneg_false`). -/
theorem Bxi_nonneg (s : ℝ) (hs : -1 ≤ s) : 0 ≤ Bxi s := by
  unfold Bxi
  refine div_nonneg (Real.log_nonneg ?_) ln3_pos'.le
  have := XiGrowthBound.Tgb_nonneg (8 * (s + 1) + 1) (by linarith)
  unfold XiM
  nlinarith [sq_nonneg (8 * (s + 1) + 1)]

/-- `Tgb (−1) = 0` with mathlib's `rpow` (`(−1/π)^(−1/2) = 0`). -/
theorem Tgb_neg_one : Tgb (-1) = 0 := by
  have h : ((-1 : ℝ) / π) ^ ((-1 : ℝ) / 2) = 0 := by
    rw [Real.rpow_def_of_neg (by have := Real.pi_pos; apply div_neg_of_neg_of_pos <;> linarith)]
    rw [show (-1 : ℝ) / 2 * π = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  unfold Tgb; rw [h]; simp

/-- Rocq's unrestricted `Bxi_nonneg` fails with mathlib's `rpow`: some `Bxi s < 0`. -/
theorem Bxi_nonneg_false : ∃ s : ℝ, Bxi s < 0 := by
  have hcont : ContinuousOn XiM (Set.Icc (-3) (-2)) := by
    intro u hu
    have hu1 : u + 1 < 0 := by linarith [hu.2]
    have hpi := Real.pi_pos
    have hne : (u + 1) / π ≠ 0 := (div_neg_of_neg_of_pos hu1 hpi).ne
    have hr : ContinuousAt (fun v : ℝ => ((v + 1) / π) ^ ((v + 1) / 2)) u :=
      ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl hne)
    refine ContinuousAt.continuousWithinAt ?_
    unfold XiM Tgb
    fun_prop
  have h3 := XiLnBound.XiM_neg3
  have h2 : XiM (-2) = 1 / 2 := by
    unfold XiM; rw [show (-2 : ℝ) + 1 = -1 by norm_num, Tgb_neg_one]; norm_num
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (by norm_num) hcont
    (show (1 / 8 : ℝ) ∈ Set.Icc (XiM (-3)) (XiM (-2)) by rw [h2]; constructor <;> linarith)
  refine ⟨u / 8 - 1, ?_⟩
  unfold Bxi
  rw [show 8 * (u / 8 - 1 + 1) = u by ring, hu]
  refine div_neg_of_neg_of_pos ?_ ln3_pos'
  exact Real.log_neg (by norm_num) (by norm_num)

/-- ORACLE: spectral-theory/XiBubBound.v : Bub_mono. -/
theorem Bub_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : Bub a ≤ Bub b :=
  div_le_div_of_nonneg_right (XiLxiMajor.Lxi_mono _ _ (by linarith) (by linarith)) ln3_pos'.le

/-- ORACLE: spectral-theory/XiBubBound.v : Bub_le.
`Bub (80 r) ≤ log M0 + 8 log r + 2592 r log r` for `r ≥ 648`. -/
theorem Bub_le (r : ℝ) (hr : 648 ≤ r) :
    Bub (80 * r) ≤ Real.log M0 + 8 * Real.log r + 2592 * (r * Real.log r) := by
  have Hlnr := ln_ge1 r (by linarith)
  have HLnn : 0 ≤ Lxi (8 * (80 * r) + 8) := XiLnBound.Lxi_nonneg _ (by linarith)
  have Hstep : Bub (80 * r) ≤ Lxi (8 * (80 * r) + 8) := div_le_self HLnn ln3_ge1
  have Hln : Real.log (8 * (80 * r) + 8) ≤ 2 * Real.log r :=
    (Real.log_le_log (by linarith) (by linarith : 8 * (80 * r) + 8 ≤ 648 * r)).trans
      (ln_scal_le 648 r (by norm_num) hr)
  have Hln0 : 0 ≤ Real.log (8 * (80 * r) + 8) := Real.log_nonneg (by linarith)
  have HL := XiLxiMajor.Lxi_le (8 * (80 * r) + 8) (by linarith)
  have Hpr : (8 * (80 * r) + 8) * Real.log (8 * (80 * r) + 8) ≤ 648 * r * (2 * Real.log r) :=
    mul_le_mul (by linarith) Hln Hln0 (by linarith)
  linarith

/-! ## B. The truncation index is logarithmic -/

/-- ORACLE: spectral-theory/XiBubBound.v : K_le_log. `2^K < 80 r`, `r ≥ 80` ⇒ `K ≤ 4 log r`. -/
theorem K_le_log (K : ℕ) (r : ℝ) (hr : 80 ≤ r) (hK : (2 : ℝ) ^ K < 80 * r) :
    (K : ℝ) ≤ 4 * Real.log r := by
  have H2 := Real.log_two_gt_d9
  have Hlnr := ln_ge1 r (by linarith)
  have Hln : (K : ℝ) * Real.log 2 ≤ Real.log (80 * r) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hK.le
  have H80 := ln_scal_le 80 r (by norm_num) hr
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith [mul_le_mul_of_nonneg_left H2.le hK0]

/-! ## C. The nested logarithm collapses -/

/-- ORACLE: spectral-theory/XiBubBound.v : Cb. -/
noncomputable def Cb : ℝ := |Real.log M0| + 2601

/-- ORACLE: spectral-theory/XiBubBound.v : Rbase. -/
noncomputable def Rbase : ℝ := 2700 + |Real.log M0|

/-- ORACLE: spectral-theory/XiBubBound.v : Cb_le_Rbase. -/
theorem Cb_le_Rbase : Cb ≤ Rbase := by unfold Cb Rbase; linarith

theorem le648_of_Rbase {r : ℝ} (hr : Rbase ≤ r) : 648 ≤ r := by
  unfold Rbase at hr; linarith [abs_nonneg (Real.log M0)]

/-- ORACLE: spectral-theory/XiBubBound.v : lnBxi_le.
`log (Bxi (80 r) + 1) ≤ 3 log r` for `r ≥ Rbase`. -/
theorem lnBxi_le (r : ℝ) (hr : Rbase ≤ r) : Real.log (Bxi (80 * r) + 1) ≤ 3 * Real.log r := by
  have HMa := abs_nonneg (Real.log M0)
  have Hr648 := le648_of_Rbase hr
  have Hlnr := ln_ge1 r (by linarith)
  have HB0 := Bxi_nonneg (80 * r) (by linarith)
  have HBub := Bub_le r Hr648
  have HBB := Bxi_le_Bub (80 * r) (by linarith)
  have Hlin := RLogPower.ln_le_lin r (by linarith)
  have HM := le_abs_self (Real.log M0)
  have Hrr : r ≤ r ^ 2 := by nlinarith
  have Hrl : r * Real.log r ≤ r ^ 2 := by nlinarith
  have Hone : 1 ≤ r ^ 2 := by nlinarith
  have HMr : |Real.log M0| ≤ |Real.log M0| * r ^ 2 := by nlinarith
  have HCbe : Cb * r ^ 2 = |Real.log M0| * r ^ 2 + 2601 * r ^ 2 := by unfold Cb; ring
  have Hsq : Bxi (80 * r) + 1 ≤ Cb * r ^ 2 := by rw [HCbe]; nlinarith
  have HCb : 0 < Cb := by unfold Cb; linarith
  have HlnCb : Real.log Cb ≤ Real.log r := Real.log_le_log HCb (Cb_le_Rbase.trans hr)
  calc Real.log (Bxi (80 * r) + 1) ≤ Real.log (Cb * r ^ 2) :=
        Real.log_le_log (by linarith) Hsq
    _ = Real.log Cb + 2 * Real.log r := by
        rw [Real.log_mul HCb.ne' (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 3 * Real.log r := by linarith

/-! ## D. The whole minimum-modulus loss -/

/-- ORACLE: spectral-theory/XiBubBound.v : Cu. `5 |log M0| + 13000 + 60 agrow`. -/
noncomputable def Cu : ℝ := 5 * |Real.log M0| + 13000 + 60 * agrow

/-- ORACLE: spectral-theory/XiBubBound.v : negLBexp_bound.
Under `XiProdLower`'s circle hypotheses, `−LBexp rr del K ≤ Cu · r (log r)²`. -/
theorem negLBexp_bound (r rr del : ℝ) (K : ℕ) (Hr : Rbase ≤ r) (Hlo : 2 * r ≤ rr)
    (Hhi : rr ≤ 4 * r) (Hd0 : 0 < del) (Hdr : del ≤ r) (Hdb : r / (Bxi (80 * r) + 1) ≤ del)
    (HK1 : 10 * rr ≤ 2 ^ K) (HK2 : (2 : ℝ) ^ K < 20 * rr) :
    -LBexp rr del K ≤ Cu * (r * Real.log r ^ 2) := by
  have HM0a := abs_nonneg (Real.log M0)
  have HM0 := le_abs_self (Real.log M0)
  have Hr648 := le648_of_Rbase Hr
  set L := Real.log r with hL
  have Hlnr : 1 ≤ L := ln_ge1 r (by linarith)
  have Hag := agrow_nonneg
  have H2Klo : 20 * r ≤ 2 ^ K := by linarith
  have H2Khi : (2 : ℝ) ^ K < 80 * r := by linarith
  have H2Kpos : (0 : ℝ) < 2 ^ K := by positivity
  have HKlog := K_le_log K r (by linarith) H2Khi
  have HK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have HlnK : Real.log (2 ^ K) ≤ 2 * L :=
    (Real.log_le_log H2Kpos H2Khi.le).trans (ln_scal_le 80 r (by norm_num) (by linarith))
  have HB0 := Bxi_nonneg (80 * r) (by linarith)
  have Hdel_lo : L - Real.log (Bxi (80 * r) + 1) ≤ Real.log del := by
    rw [hL, ← Real.log_div (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) Hdb
  have HlnB := lnBxi_le r Hr
  have Hbr : Real.log (2 ^ K) - Real.log del ≤ 5 * L := by linarith
  have Hbr0 : 0 ≤ Real.log (2 ^ K) - Real.log del := by
    have := Real.log_le_log Hd0 (show del ≤ 2 ^ K by linarith); linarith
  have HBxiK : Bxi (2 ^ K) ≤ Real.log M0 + 8 * L + 2592 * (r * L) :=
    ((Bxi_le_Bub _ H2Kpos.le).trans (Bub_mono _ _ H2Kpos.le H2Khi.le)).trans (Bub_le r Hr648)
  have HBxiK0 := Bxi_nonneg (2 ^ K) (by linarith)
  have HA : -(Bxi (2 ^ K) * Real.log (del / 2 ^ K)) ≤
      (Real.log M0 + 8 * L + 2592 * (r * L)) * (5 * L) := by
    rw [Real.log_div Hd0.ne' H2Kpos.ne',
      show -(Bxi (2 ^ K) * (Real.log del - Real.log (2 ^ K)))
        = Bxi (2 ^ K) * (Real.log (2 ^ K) - Real.log del) by ring]
    exact mul_le_mul HBxiK Hbr Hbr0 (HBxiK0.trans HBxiK)
  -- piece B
  have HAser0 : 0 ≤ Aser K := by rw [Aser_closed]; positivity
  have HAser : Aser K ≤ 10 * L ^ 2 := by
    rw [Aser_closed]
    have := mul_le_mul HKlog (by linarith : (K : ℝ) + 1 ≤ 4 * L + 1) (by positivity)
      (by linarith)
    nlinarith
  have HB : rr * (agrow * Aser K) ≤ 40 * agrow * (r * L ^ 2) := by
    have H1 : agrow * Aser K ≤ agrow * (10 * L ^ 2) := mul_le_mul_of_nonneg_left HAser Hag
    have := mul_le_mul Hhi H1 (mul_nonneg Hag HAser0) (by linarith)
    nlinarith
  -- piece C
  have HC : 2 * rr ^ 2 * (agrow * (2 * ((K : ℝ) + 2) / 2 ^ K)) ≤ 20 * agrow * (r * L ^ 2) := by
    have Hq : 2 * ((K : ℝ) + 2) / 2 ^ K ≤ 12 * L / (20 * r) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) H2Klo
    have Hq0 : 0 ≤ 2 * ((K : ℝ) + 2) / 2 ^ K := by positivity
    have H1 : agrow * (2 * ((K : ℝ) + 2) / 2 ^ K) ≤ agrow * (12 * L / (20 * r)) :=
      mul_le_mul_of_nonneg_left Hq Hag
    have Hrr2 : rr ^ 2 ≤ 16 * r ^ 2 := by nlinarith
    have Hchain : 2 * rr ^ 2 * (agrow * (2 * ((K : ℝ) + 2) / 2 ^ K))
        ≤ 2 * (16 * r ^ 2) * (agrow * (12 * L / (20 * r))) :=
      mul_le_mul (by linarith) H1 (mul_nonneg Hag Hq0) (by positivity)
    have He : 2 * (16 * r ^ 2) * (agrow * (12 * L / (20 * r))) = agrow * (96 / 5) * (r * L) := by
      field_simp; ring
    have Hs : agrow * (96 / 5) * (r * L) ≤ agrow * (96 / 5) * (r * L ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
        (by positivity)
    have Hnn : 0 ≤ agrow * (r * L ^ 2) := by positivity
    linarith
  -- assemble
  have Hfold2 : L ^ 2 ≤ r * L ^ 2 := le_mul_of_one_le_left (sq_nonneg L) (by linarith)
  have HLL : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) Hlnr
  have Hfold1 : L ≤ r * L ^ 2 := HLL.trans Hfold2
  have HAexp : (Real.log M0 + 8 * L + 2592 * (r * L)) * (5 * L)
      ≤ (5 * |Real.log M0| + 13000) * (r * L ^ 2) := by
    have E : (Real.log M0 + 8 * L + 2592 * (r * L)) * (5 * L)
        = 5 * Real.log M0 * L + 40 * L ^ 2 + 12960 * (r * L ^ 2) := by ring
    rw [E]
    have T0 : 5 * Real.log M0 * L ≤ 5 * |Real.log M0| * L :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have T1 : 5 * |Real.log M0| * L ≤ 5 * |Real.log M0| * (r * L ^ 2) :=
      mul_le_mul_of_nonneg_left Hfold1 (by linarith)
    have T2 : (5 * |Real.log M0| + 13000) * (r * L ^ 2)
        = 5 * |Real.log M0| * (r * L ^ 2) + 13000 * (r * L ^ 2) := by ring
    rw [T2]; linarith
  have HL : -LBexp rr del K = -(Bxi (2 ^ K) * Real.log (del / 2 ^ K)) + rr * (agrow * Aser K)
      + 2 * rr ^ 2 * (agrow * (2 * ((K : ℝ) + 2) / 2 ^ K)) := by unfold LBexp; ring
  have HCu : Cu * (r * L ^ 2) = (5 * |Real.log M0| + 13000) * (r * L ^ 2)
      + 40 * agrow * (r * L ^ 2) + 20 * agrow * (r * L ^ 2) := by unfold Cu; ring
  rw [HL, HCu]
  linarith

/-! ## Beyond Rocq: the canonical product on a good circle -/

/-- **Minimum modulus of ξ's canonical product**: for every enumeration `ρ` of ξ's zeros and
`r ≥ Rbase` there is `rr ∈ [2r, 4r]` with `exp (−Cu r (log r)²) ≤ ‖hadProd ρ w‖` on
`‖w‖ = rr`. -/
theorem hadProd_lower_circle (rho : ℕ → ℂ) (Henum : XiZeroEnum.ZeroEnum rho) (r : ℝ)
    (Hr : Rbase ≤ r) :
    ∃ rr : ℝ, 2 * r ≤ rr ∧ rr ≤ 4 * r ∧ ∀ w : ℂ, ‖w‖ = rr →
      Real.exp (-(Cu * (r * Real.log r ^ 2))) ≤ ‖XiHadamardProd.hadProd rho w‖ := by
  have Hr1 : 1 ≤ r := by linarith [le648_of_Rbase Hr]
  obtain ⟨rr, del, K, h1, h2, h3, h4, h5, h6, h7, h⟩ :=
    XiProdLower.xi_prod_lower_circle_uncond rho Henum r Hr1
  refine ⟨rr, h1, h2, fun w Hw => (Real.exp_le_exp.2 ?_).trans (h w Hw)⟩
  linarith [negLBexp_bound r rr del K Hr h1 h2 h3 h4 h5 h6 h7]

/-- `Cu · r (log r)² = o(r²)`. -/
theorem Cu_rln2_isLittleO :
    (fun r : ℝ => Cu * (r * Real.log r ^ 2)) =o[atTop] (fun r => r ^ 2) :=
  RLogPower.r_ln2_subquad_isLittleO.const_mul_left Cu

theorem Cu_nonneg : 0 ≤ Cu := by
  unfold Cu; have := abs_nonneg (Real.log M0); have := agrow_nonneg; positivity

/-- The majorant is `RSubQuad.SubQuad`. -/
theorem SubQuad_Cu_rln2 : RSubQuad.SubQuad (fun r : ℝ => Cu * (r * Real.log r ^ 2)) :=
  RSubQuad.SubQuad_scal Cu _ Cu_nonneg RSubQuad.SubQuad_rln2

end TDLean.Spectral.XiBubBound
