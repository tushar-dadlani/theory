/-
  TDLean.Spectral.CRemovableExtDom

  ORACLE: spectral-theory/CRemovableExtDom.v

  WHAT THE ROCQ FILE PROVES. Helpers `minus_ne` (`a ≠ b → a − b ≠ 0`), `Cmod_pos_of_ne`,
  `Cinv_diff` (`a⁻¹ − b⁻¹ = (b − a)(ab)⁻¹` for `a, b ≠ 0`); `quotient_ptcont`: for `z ≠ w`
  and `F` (ε-δ) continuous at `z`, `z' ↦ (F z' − F w)(z' − w)⁻¹` is continuous at `z`. In a
  section with `F'(w) = dw` and `F` continuous everywhere: the removable extension
  `rphi F w dw` is continuous everywhere (`rphi_ptcont_dom`, `rphi_cc_dom`), and, if `F` is
  differentiable on `{|z| < R₂}` off `w`, so is `rphi` (`rphi_holo_off_dom`). Then
  `cauchy_interior_dom`: Cauchy's formula on the circle `|z| = R` at `|w| < R` for `F`
  continuous on `ℂ`, differentiable at `w` and on `{|z| < R + 1}` off `w`. All 8 ported.

  MATHLIB IDENTIFICATIONS. `rphi F w dw = dslope F w` (`CRemovableExt.rphi_eq_dslope`), so
  `rphi_ptcont_dom` is `continuousAt_dslope_same` / `continuousAt_dslope_of_ne`
  (`continuousAt_rphi_iff`: off `w`, `rphi` is continuous at `z` iff `F` is); ε-δ
  continuity is `ContinuousAt` (`CPtcontPath.ptcont_hyp_iff`); the loop is
  `∮ z in C(0, R)` and the formula is `DiffContOnCl.circleIntegral_sub_inv_smul`.

  FINDINGS. All true as stated. `Cinv_diff` needs its hypotheses (`a = 0, b = 1` fails).
  The hypotheses of `cauchy_interior_dom` are stronger than needed: `F` need not be
  continuous on all of `ℂ` (only on the closed disc), the larger disc `R + 1` is not needed,
  and `dw` is redundant. `cauchy_interior_dom_diffContOnCl` proves it for
  `DiffContOnCl ℂ F (ball 0 R)`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCauchyInterior
import TDLean.Spectral.CRemovableExt

namespace TDLean.Spectral.CRemovableExtDom

open Complex Metric TDLean.Spectral.CPathIntegral TDLean.Spectral.CRemovableExt
  TDLean.Spectral.CCauchyInterior TDLean.Spectral.CSegInt

/-- ORACLE: spectral-theory/CRemovableExtDom.v : minus_ne. -/
theorem minus_ne (a b : ℂ) (hab : a ≠ b) : a - b ≠ 0 := sub_ne_zero.2 hab

/-- ORACLE: spectral-theory/CRemovableExtDom.v : Cmod_pos_of_ne. -/
theorem Cmod_pos_of_ne (c : ℂ) (hc : c ≠ 0) : 0 < ‖c‖ := norm_pos_iff.2 hc

/-- ORACLE: spectral-theory/CRemovableExtDom.v : Cinv_diff.
`a⁻¹ − b⁻¹ = (b − a)(ab)⁻¹` for `a, b ≠ 0`. -/
theorem Cinv_diff (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ - b⁻¹ = (b - a) * (a * b)⁻¹ := by
  field_simp

/-- The hypotheses of `Cinv_diff` are needed: it fails for `a = 0`, `b = 1`. -/
theorem not_Cinv_diff_zero : ¬ ((0 : ℂ)⁻¹ - (1 : ℂ)⁻¹ = (1 - 0) * (0 * 1)⁻¹) := by
  norm_num

/-- ORACLE: spectral-theory/CRemovableExtDom.v : quotient_ptcont.
Off the pole, the difference quotient is ε-δ continuous at `z` when `F` is. -/
theorem quotient_ptcont (F : ℂ → ℂ) (w z : ℂ) (hzw : z ≠ w)
    (Fptc : ∀ eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps) :
    ∀ eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del →
      ‖(F z' - F w) * (z' - w)⁻¹ - (F z - F w) * (z - w)⁻¹‖ < eps := by
  have hF := (CPtcontPath.ptcont_hyp_iff F z).1 Fptc
  have hq : ContinuousAt (fun z' => (F z' - F w) * (z' - w)⁻¹) z :=
    (hF.sub continuousAt_const).mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (minus_ne z w hzw))
  exact (CPtcontPath.ptcont_hyp_iff _ z).2 hq

section RemovableDom

variable {F : ℂ → ℂ} {w dw : ℂ}

/-- Off `w`, `rphi` is continuous at `z` iff `F` is (`continuousAt_dslope_of_ne`). -/
theorem continuousAt_rphi_iff (Hdw : HasDerivAt F dw w) {z : ℂ} (hz : z ≠ w) :
    ContinuousAt (rphi F w dw) z ↔ ContinuousAt F z := by
  rw [rphi_eq_dslope Hdw]; exact continuousAt_dslope_of_ne hz

/-- `rphi` is continuous at `w` given only `F'(w) = dw` (`continuousAt_dslope_same`). -/
theorem continuousAt_rphi_same (Hdw : HasDerivAt F dw w) : ContinuousAt (rphi F w dw) w := by
  rw [rphi_eq_dslope Hdw, continuousAt_dslope_same]; exact Hdw.differentiableAt

/-- ORACLE: spectral-theory/CRemovableExtDom.v : rphi_ptcont_dom.
`rphi` is ε-δ continuous everywhere, for `F` continuous with `F'(w) = dw`. -/
theorem rphi_ptcont_dom (Hdw : HasDerivAt F dw w)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps) (z : ℂ) (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖rphi F w dw z' - rphi F w dw z‖ < eps := by
  refine (CPtcontPath.ptcont_hyp_iff _ z).2 ?_ eps heps
  by_cases hz : z = w
  · subst hz; exact continuousAt_rphi_same Hdw
  · exact (continuousAt_rphi_iff Hdw hz).2 ((CPtcontPath.ptcont_hyp_iff F z).1 (Fptc z))

/-- ORACLE: spectral-theory/CRemovableExtDom.v : rphi_cc_dom. -/
theorem rphi_cc_dom (Hdw : HasDerivAt F dw w)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps) : CcontC (rphi F w dw) :=
  PerronRemovable.ptcont_CcontC _ (rphi_ptcont_dom Hdw Fptc)

/-- ORACLE: spectral-theory/CRemovableExtDom.v : rphi_holo_off_dom.
`rphi` is differentiable on `{|z| < R₂}` off `w` when `F` is. -/
theorem rphi_holo_off_dom (R2 : ℝ)
    (Fholo_disk : ∀ z, ‖z‖ < R2 → z ≠ w → ∃ d, HasDerivAt F d z)
    (z : ℂ) (hzd : ‖z‖ < R2) (hz : z ≠ w) : ∃ d, HasDerivAt (rphi F w dw) d z := by
  obtain ⟨dF, hdF⟩ := Fholo_disk z hzd hz
  have hne := minus_ne z w hz
  refine ⟨_, PerronRemovable.is_Cderiv_congr _ (fun z' => (F z' - F w) * (z' - w)⁻¹) z _
    ‖z - w‖ (norm_pos_iff.2 hne) (fun z' hz' => rphi_off z' ?_)
    (CHoloCalculus.Cderiv_div (hdF.sub_const (F w)) ((hasDerivAt_id z).sub_const w) hne)⟩
  rintro rfl
  rw [← norm_neg, neg_sub] at hz'
  exact lt_irrefl _ hz'

end RemovableDom

/-- ORACLE: spectral-theory/CRemovableExtDom.v : cauchy_interior_dom.
Cauchy's formula `∫₀^{2π} F(arc R u)(arc R u − w)⁻¹ arc' R u du = 2πi F(w)` for `F`
continuous, differentiable at `w` and on `{|z| < R + 1}` off `w`. -/
theorem cauchy_interior_dom (F : ℂ → ℂ) (Rr : ℝ) (w dw : ℂ) (HR : 0 < Rr) (HwR : ‖w‖ < Rr)
    (Hdw : HasDerivAt F dw w)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (Fholo : ∀ z, ‖z‖ < Rr + 1 → z ≠ w → ∃ d, HasDerivAt F d z) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * (z - w)⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * F w := by
  have Harc_ne : ∀ u, arc Rr u ≠ w := fun u h =>
    arc_minus_w_ne HR HwR u (sub_eq_zero.2 h)
  refine cauchy_interior_cond (R2 := Rr + 1) F (rphi F w dw) HR (by linarith) HwR
    (rphi_cc_dom Hdw Fptc) (fun u => rphi_off _ (Harc_ne u))
    (fun z hzd hz => rphi_holo_off_dom (Rr + 1) Fholo z hzd hz) (rphi_bd Hdw)
    (fun z _ => ?_)
  exact (CPtcontPath.ptcont_hyp_iff _ z).1 (rphi_ptcont_dom Hdw Fptc z)

/-- Honest domain-restricted form: `F` holomorphic on the open disc `|z| < R` and continuous
on its closure (no global continuity, no larger disc, no `dw`). -/
theorem cauchy_interior_dom_diffContOnCl {F : ℂ → ℂ} {Rr : ℝ} {w : ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 Rr)) (HwR : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * (z - w)⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * F w :=
  cauchy_interior_pathint hF HwR

/-- The Rocq hypotheses of `cauchy_interior_dom` imply `DiffContOnCl ℂ F (ball 0 R)`. -/
theorem diffContOnCl_of_dom_hyps {F : ℂ → ℂ} {Rr : ℝ} {w dw : ℂ}
    (Hdw : HasDerivAt F dw w)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (Fholo : ∀ z, ‖z‖ < Rr + 1 → z ≠ w → ∃ d, HasDerivAt F d z) :
    DiffContOnCl ℂ F (ball 0 Rr) := by
  have hc : Continuous F :=
    continuous_iff_continuousAt.2 fun z => (CPtcontPath.ptcont_hyp_iff F z).1 (Fptc z)
  refine ⟨fun z hz => ?_, hc.continuousOn⟩
  by_cases hzw : z = w
  · subst hzw; exact Hdw.differentiableAt.differentiableWithinAt
  · have hz' : ‖z‖ < Rr + 1 := by
      rw [mem_ball, dist_zero_right] at hz; linarith
    obtain ⟨d, hd⟩ := Fholo z hz' hzw
    exact hd.differentiableAt.differentiableWithinAt

end TDLean.Spectral.CRemovableExtDom
