/-
  TDLean.Spectral.XiLxiMajor

  ORACLE: spectral-theory/XiLxiMajor.v

  WHAT THE ROCQ FILE PROVES. For `Lxi t = log M0 + 2 log (t + 1) + (t + 1)/2 · log ((t + 1)/π)`
  (`XiLnBound.Lxi`):
  * `ln3_ge1`, `ln_ge1` (`1 ≤ log t` for `t ≥ 3`), `ln_scal_le`
    (`log (a t) ≤ 2 log t` for `1 ≤ a ≤ t`);
  * `Lxi_le`: `Lxi t ≤ log M0 + 4 log t + 2 t log t` for `t ≥ 5`;
  * `Lxi_mono`: `Lxi` is nondecreasing on `[4, ∞)`;
  * with `Lsh r = Lxi (4 (max r 0 + 80))`: `Lsh_monoR` (monotone) and `Lsh_subquad`
    (`RSubQuad.SubQuad`: eventually `≤ ε r²` for every `ε > 0`).
  All 7 results and the definition `Lsh` are ported with their names (`ln` is `Real.log`;
  every argument is positive).

  BEYOND ROCQ.
  * `Lxi_strictMonoOn`: `Lxi` is strictly increasing on `(−1, ∞)`, via
    `Lxi' t = 2/(t+1) + (log ((t+1)/π) + 1)/2 ≥ 1 + (2 − π/2)/(t+1) > 0`.
  * `Lsh_isLittleO`: `Lsh = o(r²)` (mathlib `IsLittleO`), and `Lsh_monotone`.

  FINDINGS. All 7 results true as stated, nothing vacuous. The header's claim that "Lxi is
  NOT monotone on all of [0, ∞) … the product falls before it rises" is FALSE: the term
  `(t+1)/2 · log((t+1)/π)` alone dips below `t = π/e − 1`, but `2 log (t + 1)` more than
  compensates (`Lxi_strictMonoOn`), so the shift by `80` in `Lsh` is not needed for
  monotonicity (it is still used for the size estimate). This is a header remark, not a Rocq
  result. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RLogPower
import TDLean.Spectral.RSubQuad
import TDLean.Spectral.XiZeroCount
import TDLean.Spectral.XiHgrow
import TDLean.Spectral.XiLnBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TDLean.Spectral.XiLxiMajor

open Real Filter Asymptotics
open TDLean.Spectral.XiLnBound (Lxi)
open TDLean.Spectral.XiHgrow (M0)
open TDLean.Spectral.RSubQuad (SubQuad MonoR SubQuad_le SubQuad_plus SubQuad_const
  SubQuad_scal SubQuad_rln2)

/-- ORACLE: spectral-theory/XiLxiMajor.v : ln3_ge1. -/
theorem ln3_ge1 : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact (Real.exp_one_lt_d9.trans (by norm_num)).le

/-- ORACLE: spectral-theory/XiLxiMajor.v : ln_ge1. -/
theorem ln_ge1 (t : ℝ) (ht : 3 ≤ t) : 1 ≤ Real.log t :=
  ln3_ge1.trans (Real.log_le_log (by norm_num) ht)

/-- ORACLE: spectral-theory/XiLxiMajor.v : ln_scal_le. `log (a t) ≤ 2 log t`, `1 ≤ a ≤ t`. -/
theorem ln_scal_le (a t : ℝ) (ha : 1 ≤ a) (hat : a ≤ t) :
    Real.log (a * t) ≤ 2 * Real.log t := by
  rw [Real.log_mul (by linarith) (by linarith)]
  have := Real.log_le_log (by linarith) hat
  linarith

/-! ## A. The size estimate -/

/-- ORACLE: spectral-theory/XiLxiMajor.v : Lxi_le.
`Lxi t ≤ log M0 + 4 log t + 2 t log t` for `t ≥ 5`. -/
theorem Lxi_le (t : ℝ) (ht : 5 ≤ t) :
    Lxi t ≤ Real.log M0 + 4 * Real.log t + 2 * (t * Real.log t) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hlnt := ln_ge1 t (by linarith)
  unfold Lxi
  have H1 : Real.log (t + 1) ≤ 2 * Real.log t :=
    (Real.log_le_log (by linarith) (by linarith : t + 1 ≤ 2 * t)).trans
      (ln_scal_le 2 t (by norm_num) (by linarith))
  have Hq0 : 0 ≤ Real.log ((t + 1) / π) :=
    Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
  have Hq1 : Real.log ((t + 1) / π) ≤ 2 * Real.log t :=
    (Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).2 (by nlinarith))).trans H1
  have Hprod : (t + 1) / 2 * Real.log ((t + 1) / π) ≤ t * (2 * Real.log t) :=
    mul_le_mul (by linarith) Hq1 Hq0 (by linarith)
  linarith

/-! ## B. Monotonicity -/

/-- ORACLE: spectral-theory/XiLxiMajor.v : Lxi_mono. `Lxi` is nondecreasing on `[4, ∞)`. -/
theorem Lxi_mono (a b : ℝ) (ha : 4 ≤ a) (hab : a ≤ b) : Lxi a ≤ Lxi b := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  unfold Lxi
  have H1 : Real.log (a + 1) ≤ Real.log (b + 1) := Real.log_le_log (by linarith) (by linarith)
  have Hqa0 : 0 ≤ Real.log ((a + 1) / π) :=
    Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
  have Hq : Real.log ((a + 1) / π) ≤ Real.log ((b + 1) / π) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have Hprod : (a + 1) / 2 * Real.log ((a + 1) / π) ≤ (b + 1) / 2 * Real.log ((b + 1) / π) :=
    mul_le_mul (by linarith) Hq Hqa0 (by linarith)
  linarith

/-! ## C. The shifted form -/

/-- ORACLE (definition): spectral-theory/XiLxiMajor.v : Lsh. `Lxi (4 (max r 0 + 80))`. -/
noncomputable def Lsh (r : ℝ) : ℝ := Lxi (4 * (max r 0 + 80))

/-- ORACLE: spectral-theory/XiLxiMajor.v : Lsh_monoR. -/
theorem Lsh_monoR : MonoR Lsh := by
  intro a b hab
  unfold Lsh
  have hm : max a 0 ≤ max b 0 := max_le_max hab le_rfl
  have h0 : 0 ≤ max a 0 := le_max_right _ _
  exact Lxi_mono _ _ (by linarith) (by linarith)

/-- ORACLE: spectral-theory/XiLxiMajor.v : Lsh_subquad. `Lsh` is eventually `≤ ε r²`. -/
theorem Lsh_subquad : SubQuad Lsh := by
  refine SubQuad_le Lsh (fun r => Real.log M0 + 40 * (r * (Real.log r) ^ 2))
    (SubQuad_plus _ _ (SubQuad_const _) (SubQuad_scal 40 _ (by norm_num) SubQuad_rln2))
    ⟨80, fun r hr => ?_⟩
  have hmax : max r 0 = r := max_eq_left (by linarith)
  unfold Lsh
  rw [hmax]
  have hlnr := ln_ge1 r (by linarith)
  have HL := Lxi_le (4 * (r + 80)) (by linarith)
  have Hln8 : Real.log (4 * (r + 80)) ≤ 2 * Real.log r :=
    (Real.log_le_log (by linarith) (by linarith : 4 * (r + 80) ≤ 8 * r)).trans
      (ln_scal_le 8 r (by norm_num) (by linarith))
  have Hln0 : 0 ≤ Real.log (4 * (r + 80)) := Real.log_nonneg (by linarith)
  have Hpr : 4 * (r + 80) * Real.log (4 * (r + 80)) ≤ 8 * r * (2 * Real.log r) :=
    mul_le_mul (by linarith) Hln8 Hln0 (by linarith)
  have Hs1 : Real.log r ≤ r * (Real.log r) ^ 2 := by nlinarith
  have Hs2 : r * Real.log r ≤ r * (Real.log r) ^ 2 := by nlinarith
  linarith

/-! ## Beyond Rocq -/

/-- The derivative of `Lxi` at `t > −1`. -/
theorem hasDerivAt_Lxi (t : ℝ) (ht : -1 < t) :
    HasDerivAt Lxi (2 / (t + 1) + (Real.log ((t + 1) / π) + 1) / 2) t := by
  have h1 : t + 1 ≠ 0 := by linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hq : (t + 1) / π ≠ 0 := div_ne_zero h1 hpi
  have dlin : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
  have dA := (dlin.log h1).const_mul 2
  have dq : HasDerivAt (fun s : ℝ => (s + 1) / π) (1 / π) t := dlin.div_const π
  have dB := ((dlin.div_const 2).mul (dq.log hq))
  have := (dA.const_add (Real.log M0)).add dB
  convert this using 1
  field_simp

/-- **`Lxi` is strictly increasing on `(−1, ∞)`** (contrary to the Rocq header). -/
theorem Lxi_strictMonoOn : StrictMonoOn Lxi (Set.Ioi (-1)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi _)
    (fun t ht => (hasDerivAt_Lxi t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_Lxi t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  rw [interior_Ioi] at ht
  have ht' : 0 < t + 1 := by simp at ht; linarith
  have hpi4 := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  -- `log x ≥ 1 − 1/x` at `x = (t+1)/π`
  have hlog : 1 - π / (t + 1) ≤ Real.log ((t + 1) / π) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (t + 1) / π by positivity)
    rwa [inv_div] at this
  have : 2 / (t + 1) - π / (2 * (t + 1)) > 0 := by
    rw [div_sub_div _ _ ht'.ne' (by positivity)]
    apply div_pos _ (by positivity)
    nlinarith
  have e : π / (2 * (t + 1)) = (π / (t + 1)) / 2 := by field_simp
  rw [e] at this
  linarith

/-- `Lxi` is monotone on `[0, ∞)`. -/
theorem Lxi_monotoneOn : MonotoneOn Lxi (Set.Ici 0) :=
  (Lxi_strictMonoOn.monotoneOn).mono fun t ht => by simp at ht ⊢; linarith

/-- `Lsh` is monotone in mathlib's sense. -/
theorem Lsh_monotone : Monotone Lsh := Lsh_monoR

/-- **`Lsh = o(r²)`** (mathlib `IsLittleO`); the Rocq `SubQuad` is one direction of this. -/
theorem Lsh_isLittleO : Lsh =o[atTop] fun r => r ^ 2 := by
  have hL : ∀ᶠ r in atTop, 0 ≤ Lsh r := by
    filter_upwards [eventually_ge_atTop 0] with r hr
    unfold Lsh
    exact XiLnBound.Lxi_nonneg _ (by linarith [le_max_right r 0])
  refine IsLittleO.of_bound fun c hc => ?_
  obtain ⟨R0, -, hb⟩ := Lsh_subquad c hc
  filter_upwards [hL, eventually_ge_atTop R0] with r h0 hr
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (sq_nonneg r)]
  exact hb r hr

end TDLean.Spectral.XiLxiMajor
