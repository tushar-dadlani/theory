/-
  TDLean.Spectral.LandauerBound

  ORACLE: spectral-theory/LandauerBound.v

  What the Rocq file proves. Over the classical Rocq reals it defines
  `plogp x := if x ≤ 0 then 0 else x ln x` and the binary entropy
  `Hb p := -(plogp p + plogp (1-p))`, and proves `plogp_pos`, `plogp_zero`,
  `ln (1/2) = -ln 2`, `0 < ln 2`, `Hb (1/2) = ln 2`, `Hb 0 = Hb 1 = 0` and
  `Hb (1/2) - Hb 0 = ln 2`. In a section with `k T : R`, `0 < k`, `0 < T` it defines
  `landauer_min dH := k T dH` and proves `landauer_min (Hb (1/2) - Hb 0) = k T ln 2`,
  `0 < k T ln 2`, the "second-law" form `Q ≥ kT(Hb(1/2) - Hb 0) → Q ≥ kT ln 2`, and the
  conjunction `landauer_kT_ln2`. All are ported with `ℝ`, `Real.log`.

  mathlib identifications.
  * `plogp_eq_neg_negMulLog : 0 ≤ x → plogp x = -Real.negMulLog x`.
  * `Hb_eq_binEntropy : 0 ≤ p ≤ 1 → Hb p = Real.binEntropy p`; with it `Hb_half` is
    mathlib's `Real.binEntropy_two_inv` (re-derived independently here first).
  * Outside `[0,1]` the two differ: `Hb` truncates `plogp` to `0` on `x ≤ 0`, while
    `binEntropy` uses `log x = log |x|` (`Hb_ne_binEntropy_neg_two`: `Hb (-2) ≠
    binEntropy (-2)`). The Rocq theorems only evaluate `Hb` at `0, 1/2, 1`.

  Findings.
  * `erase_fair_bit_heat` and `landauer_inequality` are `bit_entropy_drop` rewritten under
    `k*T*·`; they use neither `0 < k` nor `0 < T`. Only `landauer_cost_positive` does.
    The "second law" is a hypothesis of `landauer_inequality`, not proved — as the Rocq
    header says. The mathematical content of the file is `Hb (1/2) = ln 2`.
  * Axioms. The Rocq file uses the classical `Reals` axioms (`Print Assumptions` is not
    closed; its own header says so) — it is *not* a constructive `CReal` result, contrary
    to the grouping in LEDGER §2; its `Q` counterpart `LandauerBoundL.v` is the closed one.
    The Lean results here report `[propext, Classical.choice, Quot.sound]` (tier L1).
-/
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace TDLean.Spectral.LandauerBound

open Real

/-! ## Section 1: Shannon entropy of a Bernoulli bit -/

/-- ORACLE: spectral-theory/LandauerBound.v : plogp. `x log x` with `0 log 0 = 0`,
  truncated to `0` on all of `x ≤ 0`. -/
noncomputable def plogp (x : ℝ) : ℝ := if x ≤ 0 then 0 else x * Real.log x

/-- ORACLE: spectral-theory/LandauerBound.v : Hb. Binary entropy in nats. -/
noncomputable def Hb (p : ℝ) : ℝ := -(plogp p + plogp (1 - p))

/-- ORACLE: spectral-theory/LandauerBound.v : plogp_pos. -/
theorem plogp_pos (x : ℝ) (hx : 0 < x) : plogp x = x * Real.log x := by
  simp [plogp, not_le.mpr hx]

/-- ORACLE: spectral-theory/LandauerBound.v : plogp_zero. -/
theorem plogp_zero : plogp 0 = 0 := by simp [plogp]

/-- ORACLE: spectral-theory/LandauerBound.v : ln_half. -/
theorem ln_half : Real.log (1 / 2) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

/-- ORACLE: spectral-theory/LandauerBound.v : ln2_pos. -/
theorem ln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- ORACLE: spectral-theory/LandauerBound.v : Hb_half. The fair bit has entropy `ln 2`. -/
theorem Hb_half : Hb (1 / 2) = Real.log 2 := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [Hb, h, plogp_pos _ (by norm_num), ln_half]
  ring

/-- ORACLE: spectral-theory/LandauerBound.v : Hb_zero. -/
theorem Hb_zero : Hb 0 = 0 := by
  rw [Hb, sub_zero, plogp_zero, plogp_pos 1 one_pos, Real.log_one]; ring

/-- ORACLE: spectral-theory/LandauerBound.v : Hb_one. -/
theorem Hb_one : Hb 1 = 0 := by
  rw [Hb, sub_self, plogp_zero, plogp_pos 1 one_pos, Real.log_one]; ring

/-- ORACLE: spectral-theory/LandauerBound.v : bit_entropy_drop. -/
theorem bit_entropy_drop : Hb (1 / 2) - Hb 0 = Real.log 2 := by
  rw [Hb_half, Hb_zero, sub_zero]

/-! ## Section 2: the Landauer bound `k T ln 2` (`k`, `T` explicit) -/

/-- ORACLE: spectral-theory/LandauerBound.v : landauer_min. -/
noncomputable def landauer_min (k T dH : ℝ) : ℝ := k * T * dH

/-- ORACLE: spectral-theory/LandauerBound.v : erase_fair_bit_heat. Uses no positivity. -/
theorem erase_fair_bit_heat (k T : ℝ) :
    landauer_min k T (Hb (1 / 2) - Hb 0) = k * T * Real.log 2 := by
  rw [landauer_min, bit_entropy_drop]

/-- ORACLE: spectral-theory/LandauerBound.v : landauer_cost_positive. -/
theorem landauer_cost_positive (k T : ℝ) (kpos : 0 < k) (Tpos : 0 < T) :
    0 < k * T * Real.log 2 :=
  mul_pos (mul_pos kpos Tpos) ln2_pos

/-- ORACLE: spectral-theory/LandauerBound.v : landauer_inequality. The second law is the
  hypothesis; the proof is `bit_entropy_drop` rewritten in it. -/
theorem landauer_inequality (k T Q : ℝ) (H : Q ≥ k * T * (Hb (1 / 2) - Hb 0)) :
    Q ≥ k * T * Real.log 2 := by
  rwa [bit_entropy_drop] at H

/-- ORACLE: spectral-theory/LandauerBound.v : landauer_kT_ln2. -/
theorem landauer_kT_ln2 (k T : ℝ) (kpos : 0 < k) (Tpos : 0 < T) :
    Hb (1 / 2) = Real.log 2
    ∧ Hb 0 = 0
    ∧ landauer_min k T (Hb (1 / 2) - Hb 0) = k * T * Real.log 2
    ∧ 0 < k * T * Real.log 2
    ∧ (∀ Q, Q ≥ k * T * (Hb (1 / 2) - Hb 0) → Q ≥ k * T * Real.log 2) :=
  ⟨Hb_half, Hb_zero, erase_fair_bit_heat k T, landauer_cost_positive k T kpos Tpos,
    landauer_inequality k T⟩

/-- Non-vacuity of `landauer_kT_ln2`: at `k = T = 1` the floor is `ln 2 > 0`. -/
theorem landauer_kT_ln2_nonvacuous :
    ∃ k T : ℝ, 0 < k ∧ 0 < T ∧ landauer_min k T (Hb (1 / 2) - Hb 0) = Real.log 2 :=
  ⟨1, 1, one_pos, one_pos, by rw [erase_fair_bit_heat]; ring⟩

/-! ## mathlib identifications -/

/-- `plogp` agrees with `-negMulLog` on `[0, ∞)`. -/
theorem plogp_eq_neg_negMulLog (x : ℝ) (hx : 0 ≤ x) : plogp x = -Real.negMulLog x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [plogp_zero]
  · rw [plogp_pos x hx, Real.negMulLog]; ring

/-- `Hb` agrees with mathlib's `Real.binEntropy` on `[0, 1]`. -/
theorem Hb_eq_binEntropy (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Hb p = Real.binEntropy p := by
  rw [Hb, plogp_eq_neg_negMulLog p h0, plogp_eq_neg_negMulLog (1 - p) (by linarith),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- `Hb_half` read through mathlib: `binEntropy (1/2) = log 2`. -/
theorem Hb_half_via_binEntropy : Hb (1 / 2) = Real.log 2 := by
  rw [Hb_eq_binEntropy _ (by norm_num) (by norm_num), one_div, Real.binEntropy_two_inv]

/-- Outside `[0,1]`, `Hb` and `binEntropy` differ: `Hb (-2) = -3 log 3` (the `plogp (-2)`
  term is truncated to `0`) while `binEntropy (-2) = 2 log 2 - 3 log 3` (mathlib's
  `log (-2) = log 2`). -/
theorem Hb_ne_binEntropy_neg_two : Hb (-2) ≠ Real.binEntropy (-2) := by
  have h : (1 : ℝ) - -2 = 3 := by norm_num
  have h2 : Real.log ((-2 : ℝ)⁻¹) = -Real.log 2 := by
    rw [Real.log_inv, Real.log_neg_eq_log]
  have h3 : Real.log ((3 : ℝ)⁻¹) = -Real.log 3 := Real.log_inv 3
  rw [Hb, h, plogp, if_pos (by norm_num), plogp_pos 3 (by norm_num), Real.binEntropy, h,
    h2, h3]
  have := ln2_pos
  intro hc
  linarith

end TDLean.Spectral.LandauerBound
