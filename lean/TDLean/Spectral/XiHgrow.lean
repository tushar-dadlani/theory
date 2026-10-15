/-
  TDLean.Spectral.XiHgrow

  ORACLE: spectral-theory/XiHgrow.v

  WHAT THE ROCQ FILE PROVES. The growth hypothesis `Hgrow` of `XiZeroDensity.xi_sum_inv_sq`:
    `xi_Hgrow : Bxi (2^{k+1}) ≤ agrow · (k + 1) · 2^k`
  for an explicit but symbolic constant `agrow = Agrow / ln 3`,
  `Agrow = |ln M0| + 2 Lc + (25/2) Lc`, `Lc = ln 25 + ln 2`, `M0 = 2 + 4 Kc`,
  `Kc = (1 − e^{−π})⁻¹ · e^{−π/2}/(π/2)`. Route: `Tgb u ≤ Kc (u/π)^{u/2}` (`Tgb_le_Kc`), so
  `ln(2 + 4u² Tgb u) ≤ ln M0 + 2 ln u + (u/2) ln(u/π)` for `u ≥ 9` (`ln4XiM_bound`), at
  `u = 16 · 2^k + 9`. Then `xi_sum_inv_sq_uncond` / `xi_sum_inv_sq_mult_uncond`:
  `∑ 1/|ρ|² ≤ 4 agrow` over duplicate-free (resp. peel, i.e. with multiplicity) lists of zeros
  of `ξ` with `|ρ| ≥ 1`. All 18 Rocq lemmas/theorems and the 5 definitions are ported.

  TRANSCRIPTION. Rocq `ln`, `Rpower` are `CoqReals.ln`, `CoqReals.Rpower` in `ln_Rpower`,
  `Rpower_ge1` (true for every real base there); elsewhere the arguments are positive and
  `Real.log`, `x ^ y` (rpow) are used (`CoqReals.ln_of_pos`, `Rpower_eq_rpow`). `Tgb` is
  `XiGrowthBound.Tgb`, `Bxi` is `XiZeroDensity.Bxi`. Rocq's `Tgb_pos` holds for every `u`
  because Rocq's `Rpower` is an `exp`; with rpow it is stated for `u > 0` (`Tgb_pos`), and for
  every `u` in Rocq's form (`Tgb_pos_coq`).

  BEYOND ROCQ.
  * `xi_Hgrow_642`: `XiZeroDensity.Bxi_growth` is the same hypothesis with the numeric
    constant `642` (`agrow` is left symbolic, as in Rocq).
  * `summable_xi_zeros_inv_sq`: re-exported from `XiZeroDensity`: `ρ ↦ ‖ρ‖⁻²` is `Summable`
    over the set of zeros of `ξ`.

  FINDINGS. True as stated and not vacuous. The file was already superseded in Lean:
  `XiZeroDensity.Bxi_growth` proves `Hgrow` with `a = 642`. Nothing here bears on where the
  zeros of `ξ` lie (no RH content): it is the genus-1 convergence `∑ 1/|ρ|² < ∞` only. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiZeroDensity
import TDLean.Spectral.XiGrowthBound
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.XiHgrow

open Real
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroCount (XiM)
open TDLean.Spectral.XiGrowthBound (Tgb)
open TDLean.Spectral.XiZeroDensity (Bxi XiPeel)
open TDLean.Spectral.CDyadicSum (sumlist invsq)

/-! ## A. elementary monotonicity helpers -/

/-- ORACLE: spectral-theory/XiHgrow.v : exp_le_mono. -/
theorem exp_le_mono (x y : ℝ) (h : x ≤ y) : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/XiHgrow.v : ln_le_mono. -/
theorem ln_le_mono (x y : ℝ) (hx : 0 < x) (h : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx h

/-- ORACLE: spectral-theory/XiHgrow.v : ln_Rpower.
Rocq's `ln (Rpower x y) = y · ln x`, for every real `x` (Rocq `ln = 0` on `(-∞, 0]`). -/
theorem ln_Rpower (x y : ℝ) : CoqReals.ln (CoqReals.Rpower x y) = y * CoqReals.ln x := by
  rw [CoqReals.Rpower, CoqReals.ln_of_pos (Real.exp_pos _), Real.log_exp]

/-- ORACLE: spectral-theory/XiHgrow.v : Rpower_ge1. -/
theorem Rpower_ge1 (x y : ℝ) (hx : 1 ≤ x) (hy : 0 ≤ y) : 1 ≤ CoqReals.Rpower x y := by
  rw [CoqReals.Rpower_eq_rpow (by linarith)]
  exact Real.one_le_rpow hx hy

/-- ORACLE: spectral-theory/XiHgrow.v : PI_lb2. -/
theorem PI_lb2 : 2 < π := by linarith [Real.pi_gt_three]

/-! ## B. the `Tgb` majorant, with the exponential factor dropped -/

/-- ORACLE (definition): spectral-theory/XiHgrow.v : Kc. -/
noncomputable def Kc : ℝ := (1 - Real.exp (-π))⁻¹ * (Real.exp (-(π / 2)) / (π / 2))

/-- ORACLE: spectral-theory/XiHgrow.v : Kc_pos. -/
theorem Kc_pos : 0 < Kc := by
  have hpi := Real.pi_pos
  have he : Real.exp (-π) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  unfold Kc
  have : 0 < (1 - Real.exp (-π))⁻¹ := inv_pos.2 (by linarith)
  positivity

theorem Tgb_eq (u : ℝ) : Tgb u = Kc * (u / π) ^ (u / 2) * Real.exp (-(u / 2)) := by
  unfold Tgb Kc; ring

/-- ORACLE: spectral-theory/XiHgrow.v : Tgb_le_Kc.
`Tgb u ≤ Kc (u/π)^{u/2}` for `u ≥ 0` (Rocq `Rpower` = rpow here: `CoqReals.Rpower_eq_rpow`). -/
theorem Tgb_le_Kc (u : ℝ) (hu : 0 ≤ u) : Tgb u ≤ Kc * (u / π) ^ (u / 2) := by
  have hpi := Real.pi_pos
  have hR : 0 ≤ (u / π) ^ (u / 2) := Real.rpow_nonneg (by positivity) _
  have hE : Real.exp (-(u / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hK := Kc_pos
  rw [Tgb_eq]
  have : 0 ≤ Kc * (u / π) ^ (u / 2) := by positivity
  nlinarith

/-- ORACLE: spectral-theory/XiHgrow.v : Tgb_pos.
Rocq's `Tgb u > 0` for every `u` (Rocq `Rpower` is `exp (·)`); with rpow, for `u > 0`. -/
theorem Tgb_pos (u : ℝ) (hu : 0 < u) : 0 < Tgb u := by
  have hpi := Real.pi_pos
  rw [Tgb_eq]
  have := Kc_pos
  have : 0 < (u / π) ^ (u / 2) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- `Tgb_pos` for Rocq's `Tgb` (with `Rpower`), for every real `u`. -/
theorem Tgb_pos_coq (u : ℝ) :
    0 < Kc * CoqReals.Rpower (u / π) (u / 2) * Real.exp (-(u / 2)) := by
  have := Kc_pos
  have : 0 < CoqReals.Rpower (u / π) (u / 2) := Real.exp_pos _
  positivity

/-- ORACLE (definition): spectral-theory/XiHgrow.v : M0. -/
noncomputable def M0 : ℝ := 2 + 4 * Kc

/-- ORACLE: spectral-theory/XiHgrow.v : M0_pos. -/
theorem M0_pos : 0 < M0 := by unfold M0; linarith [Kc_pos]

/-! ## C. the logarithmic bound -/

/-- ORACLE: spectral-theory/XiHgrow.v : ln4XiM_bound.
For `u ≥ 9`: `ln(2 + 4u² Tgb u) ≤ ln M0 + 2 ln u + (u/2) ln(u/π)`. -/
theorem ln4XiM_bound (u : ℝ) (hu : 9 ≤ u) :
    Real.log (2 + 4 * u ^ 2 * Tgb u) ≤
      Real.log M0 + 2 * Real.log u + u / 2 * Real.log (u / π) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hK := Kc_pos
  have hM0 := M0_pos
  set Rp := (u / π) ^ (u / 2) with hRp
  have huPI : 1 ≤ u / π := by rw [le_div_iff₀ hpi]; linarith
  have hRp1 : 1 ≤ Rp := Real.one_le_rpow huPI (by linarith)
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hprod : 1 ≤ u ^ 2 * Rp := by nlinarith
  have htgb := Tgb_le_Kc u (by linarith)
  have htgb0 := Tgb_pos u (by linarith)
  have hpos : 0 < 2 + 4 * u ^ 2 * Tgb u := by positivity
  have hle : 2 + 4 * u ^ 2 * Tgb u ≤ M0 * (u ^ 2 * Rp) := by
    unfold M0
    have : u ^ 2 * Tgb u ≤ u ^ 2 * (Kc * Rp) := mul_le_mul_of_nonneg_left htgb (by positivity)
    nlinarith
  refine (Real.log_le_log hpos hle).trans (le_of_eq ?_)
  have hu0 : 0 < u := by linarith
  rw [Real.log_mul hM0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, hRp, Real.log_rpow (by positivity)]
  push_cast; ring

/-! ## D. plugging in `u = 16 · 2^k + 9` -/

/-- ORACLE (definition): spectral-theory/XiHgrow.v : Lc. -/
noncomputable def Lc : ℝ := Real.log 25 + Real.log 2

/-- ORACLE (definition): spectral-theory/XiHgrow.v : Agrow. -/
noncomputable def Agrow : ℝ := |Real.log M0| + 2 * Lc + 25 / 2 * Lc

/-- ORACLE (definition): spectral-theory/XiHgrow.v : agrow. -/
noncomputable def agrow : ℝ := Agrow / Real.log 3

/-- ORACLE: spectral-theory/XiHgrow.v : ln2_pos. -/
theorem ln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- ORACLE: spectral-theory/XiHgrow.v : ln3_pos. -/
theorem ln3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

/-- ORACLE: spectral-theory/XiHgrow.v : ln25_pos. -/
theorem ln25_pos : 0 < Real.log 25 := Real.log_pos (by norm_num)

/-- ORACLE: spectral-theory/XiHgrow.v : Lc_pos. -/
theorem Lc_pos : 0 < Lc := by unfold Lc; linarith [ln2_pos, ln25_pos]

/-- ORACLE: spectral-theory/XiHgrow.v : agrow_nonneg. -/
theorem agrow_nonneg : 0 ≤ agrow := by
  unfold agrow Agrow
  have := Lc_pos
  have := ln3_pos
  have := abs_nonneg (Real.log M0)
  positivity

/-- ORACLE: spectral-theory/XiHgrow.v : xi_Hgrow.
`Bxi (2^{k+1}) ≤ agrow · (k + 1) · 2^k` — the hypothesis `Hgrow` of
`XiZeroDensity.xi_sum_inv_sq`. -/
theorem xi_Hgrow (k : ℕ) : Bxi (2 ^ (k + 1)) ≤ agrow * ((k + 1 : ℕ) : ℝ) * 2 ^ k := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hpi2 := PI_lb2
  have hl2 := ln2_pos
  have hl3 := ln3_pos
  have hl25 := ln25_pos
  have hLc := Lc_pos
  set p : ℝ := 2 ^ k with hp
  have hp1 : 1 ≤ p := one_le_pow₀ (by norm_num)
  set u : ℝ := 16 * p + 9 with hu
  have hu9 : 9 ≤ u := by linarith
  have hu25 : u ≤ 25 * p := by linarith
  have harg : 8 * ((2 : ℝ) ^ (k + 1) + 1) + 1 = u := by rw [hu, hp, pow_succ]; ring
  have hX : 4 * XiM (8 * ((2 : ℝ) ^ (k + 1) + 1)) = 2 + 4 * u ^ 2 * Tgb u := by
    simp only [XiM]; rw [harg]; ring
  have hlnb := ln4XiM_bound u hu9
  have hlnp : Real.log p = (k : ℝ) * Real.log 2 := by rw [hp, Real.log_pow]
  have hlnu : Real.log u ≤ Real.log 25 + (k : ℝ) * Real.log 2 := by
    rw [← hlnp, ← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) hu25
  have huPI1 : 1 ≤ u / π := by rw [le_div_iff₀ hpi]; linarith
  have hlnuPI0 : 0 ≤ Real.log (u / π) := Real.log_nonneg huPI1
  have hlnuPI : Real.log (u / π) ≤ Real.log 25 + (k : ℝ) * Real.log 2 :=
    (Real.log_le_log (by linarith) (div_le_self (by linarith) (by linarith))).trans hlnu
  set Sk : ℝ := ((k + 1 : ℕ) : ℝ) with hSkdef
  have hSk : Sk = (k : ℝ) + 1 := by rw [hSkdef]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hSk1 : 1 ≤ Sk := by linarith
  have hSkp : 1 ≤ Sk * p := by nlinarith
  have hb : Real.log 25 + (k : ℝ) * Real.log 2 ≤ Lc * Sk := by
    unfold Lc; rw [hSk]; nlinarith
  have hA1 : Real.log M0 ≤ |Real.log M0| * (Sk * p) := by
    have := abs_nonneg (Real.log M0)
    nlinarith [le_abs_self (Real.log M0)]
  have hA2 : 2 * Real.log u ≤ 2 * Lc * (Sk * p) := by nlinarith
  have hA3 : u / 2 * Real.log (u / π) ≤ 25 / 2 * Lc * (Sk * p) := by
    have h1 : u / 2 * Real.log (u / π) ≤ (25 * p / 2) * (Lc * Sk) :=
      mul_le_mul (by linarith) (hlnuPI.trans hb) hlnuPI0 (by positivity)
    linarith
  unfold Bxi agrow
  rw [hX, div_le_iff₀ hl3]
  have : Agrow / Real.log 3 * Sk * p * Real.log 3 = Agrow * (Sk * p) := by
    field_simp
  rw [this]
  unfold Agrow
  nlinarith

/-! ## The genus-1 convergence input, unconditional -/

/-- ORACLE: spectral-theory/XiHgrow.v : xi_sum_inv_sq_uncond.
`∑ 1/|ρ|² ≤ 4 agrow` over duplicate-free lists of zeros of `ξ` with `|ρ| ≥ 1`. -/
theorem xi_sum_inv_sq_uncond (s : List ℂ) (Hnd : s.Nodup) (HP : ∀ x ∈ s, XiC x = 0)
    (Hlow : ∀ x ∈ s, 1 ≤ ‖x‖) : sumlist invsq s ≤ 4 * agrow :=
  XiZeroDensity.xi_sum_inv_sq agrow agrow_nonneg xi_Hgrow s Hnd HP Hlow

/-- ORACLE: spectral-theory/XiHgrow.v : xi_sum_inv_sq_mult_uncond.
The same counting multiplicity (peel lists of `ξ`). -/
theorem xi_sum_inv_sq_mult_uncond (s : List ℂ) (Hpeel : XiPeel s)
    (HP : ∀ x ∈ s, XiC x = 0) (Hlow : ∀ x ∈ s, 1 ≤ ‖x‖) : sumlist invsq s ≤ 4 * agrow :=
  XiZeroDensity.xi_sum_inv_sq_mult agrow agrow_nonneg xi_Hgrow s Hpeel HP Hlow

/-! ## Beyond Rocq -/

/-- `Hgrow` with the numeric constant `642` (`XiZeroDensity.Bxi_growth`). -/
theorem xi_Hgrow_642 (k : ℕ) : Bxi (2 ^ (k + 1)) ≤ 642 * ((k + 1 : ℕ) : ℝ) * 2 ^ k :=
  XiZeroDensity.Bxi_growth k

/-- `∑_ρ 1/|ρ|²` converges over the set of zeros of `ξ` (`XiZeroDensity`). -/
theorem summable_xi_zeros_inv_sq :
    Summable fun ρ : {z : ℂ | XiC z = 0} => (‖(ρ : ℂ)‖ ^ 2)⁻¹ :=
  XiZeroDensity.summable_xi_zeros_inv_sq

end TDLean.Spectral.XiHgrow
