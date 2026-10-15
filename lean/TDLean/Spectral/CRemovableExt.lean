/-
  TDLean.Spectral.CRemovableExt

  ORACLE: spectral-theory/CRemovableExt.v

  What the Rocq file proves. For `F : ℂ → ℂ` differentiable everywhere (`HFhol`) and
  `F'(w) = dw` (`Hdw`), the difference quotient with its removable value,
  `rphi z = dw` if `z = w`, `(F z − F w)/(z − w)` otherwise, satisfies: `rphi w = dw`
  (`rphi_w`), the off-`w` formula (`rphi_off`), `z ≠ w → z − w ≠ 0` (`minus_w_ne`), the
  remainder identity `rphi z − dw = (F z − F w − dw(z − w))/(z − w)` (`rphi_minus_dw`);
  `rphi` is bounded near `w` (`rphi_bd`), ε-δ continuous everywhere including at `w`
  (`rphi_ptcont`), `CcontC` (`rphi_cc`), and differentiable off `w` (`rphi_holo_off`).
  `Ceq_dec` decides equality in `C` (classical here).

  mathlib identifications. `rphi = dslope F w` (`rphi_eq_dslope`; needs only `Hdw`). Hence,
  by mathlib's removable-singularity theorem (`Complex.differentiableOn_dslope`), `rphi` is
  entire (`rphi_differentiable`) and analytic (`rphi_analyticAt`), and `Continuous rphi`
  (`continuous_rphi`).

  Findings. All true as stated. `rphi_holo_off` is weaker than the truth: `rphi` is also
  differentiable at `w` (`rphi_differentiable`), by the removable-singularity theorem.
  `rphi_bd` uses only `Hdw`; `rphi_ptcont`/`rphi_cc` only need `F` continuous off `w` plus
  `Hdw`, and `rphi_holo_off` only needs `F` differentiable at the point `z`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.CPtcontPath
import Mathlib.Analysis.Complex.RemovableSingularity

namespace TDLean.Spectral.CRemovableExt

open Complex Filter Topology TDLean.Spectral.CSegInt

/-- ORACLE: spectral-theory/CRemovableExt.v : Ceq_dec.
Decidability of `a = b` in `ℂ` (classical; Rocq's is by `Req_dec_T` on both components). -/
noncomputable def Ceq_dec (a b : ℂ) : Decidable (a = b) := Classical.dec _

section Removable

variable {F : ℂ → ℂ} {w dw : ℂ}

variable (F w dw) in
/-- ORACLE: spectral-theory/CRemovableExt.v : rphi.
`dw` at `w`, `(F z − F w)/(z − w)` elsewhere. -/
noncomputable def rphi (z : ℂ) : ℂ :=
  open Classical in if z = w then dw else (F z - F w) * (z - w)⁻¹

/-- ORACLE: spectral-theory/CRemovableExt.v : rphi_w. -/
theorem rphi_w : rphi F w dw w = dw := by simp [rphi]

/-- ORACLE: spectral-theory/CRemovableExt.v : rphi_off. -/
theorem rphi_off (z : ℂ) (Hz : z ≠ w) : rphi F w dw z = (F z - F w) * (z - w)⁻¹ := by
  simp [rphi, Hz]

/-- ORACLE: spectral-theory/CRemovableExt.v : minus_w_ne. -/
theorem minus_w_ne (z : ℂ) (Hz : z ≠ w) : z - w ≠ 0 := sub_ne_zero.2 Hz

/-- ORACLE: spectral-theory/CRemovableExt.v : rphi_minus_dw. -/
theorem rphi_minus_dw (z : ℂ) (Hz : z ≠ w) :
    rphi F w dw z - dw = (F z - F w - dw * (z - w)) * (z - w)⁻¹ := by
  rw [rphi_off z Hz]
  have := minus_w_ne z Hz
  field_simp

/-- mathlib: `rphi` is `dslope F w` (given `F'(w) = dw`). -/
theorem rphi_eq_dslope (Hdw : HasDerivAt F dw w) : rphi F w dw = dslope F w := by
  funext z
  by_cases hz : z = w
  · subst hz; rw [rphi_w, dslope_same, Hdw.deriv]
  · rw [rphi_off z hz, dslope_of_ne _ hz, slope_def_field, div_eq_mul_inv]

/-- The removable-singularity theorem: `rphi` is entire (Rocq only proves it off `w`). -/
theorem rphi_differentiable (HFhol : ∀ z, ∃ d, HasDerivAt F d z)
    (Hdw : HasDerivAt F dw w) : Differentiable ℂ (rphi F w dw) := by
  have hF : Differentiable ℂ F := fun z => (HFhol z).choose_spec.differentiableAt
  rw [rphi_eq_dslope Hdw, ← differentiableOn_univ,
    Complex.differentiableOn_dslope Filter.univ_mem, differentiableOn_univ]
  exact hF

/-- `rphi` is analytic everywhere. -/
theorem rphi_analyticAt (HFhol : ∀ z, ∃ d, HasDerivAt F d z)
    (Hdw : HasDerivAt F dw w) (z : ℂ) : AnalyticAt ℂ (rphi F w dw) z :=
  (rphi_differentiable HFhol Hdw).analyticAt z

/-- `rphi` is continuous. -/
theorem continuous_rphi (HFhol : ∀ z, ∃ d, HasDerivAt F d z)
    (Hdw : HasDerivAt F dw w) : Continuous (rphi F w dw) :=
  (rphi_differentiable HFhol Hdw).continuous

/-- ORACLE: spectral-theory/CRemovableExt.v : rphi_bd. Bounded near `w` (only `Hdw`). -/
theorem rphi_bd (Hdw : HasDerivAt F dw w) :
    ∃ M eta, 0 < eta ∧ ∀ z, ‖z - w‖ < eta → ‖rphi F w dw z‖ ≤ M := by
  have hc : ContinuousAt (rphi F w dw) w := by
    rw [rphi_eq_dslope Hdw, continuousAt_dslope_same]; exact Hdw.differentiableAt
  obtain ⟨del, hdel, h⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨‖dw‖ + 1, del, hdel, fun z hz => ?_⟩
  have := h (x := z) (by rwa [dist_eq_norm])
  rw [dist_eq_norm, rphi_w] at this
  have := norm_le_insert' (rphi F w dw z) dw
  linarith

/-- ORACLE: spectral-theory/CRemovableExt.v : rphi_ptcont. -/
theorem rphi_ptcont (HFhol : ∀ z, ∃ d, HasDerivAt F d z) (Hdw : HasDerivAt F dw w)
    (z : ℂ) (eps : ℝ) (Heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖rphi F w dw z' - rphi F w dw z‖ < eps :=
  (CPtcontPath.ptcont_hyp_iff _ z).2 (continuous_rphi HFhol Hdw).continuousAt eps Heps

/-- ORACLE: spectral-theory/CRemovableExt.v : rphi_cc. -/
theorem rphi_cc (HFhol : ∀ z, ∃ d, HasDerivAt F d z) (Hdw : HasDerivAt F dw w) :
    CcontC (rphi F w dw) :=
  PerronRemovable.ptcont_CcontC _ (rphi_ptcont HFhol Hdw)

/-- ORACLE: spectral-theory/CRemovableExt.v : rphi_holo_off.
(Weaker than `rphi_differentiable`.) -/
theorem rphi_holo_off (HFhol : ∀ z, ∃ d, HasDerivAt F d z) (z : ℂ) (Hz : z ≠ w) :
    ∃ d, HasDerivAt (rphi F w dw) d z := by
  obtain ⟨dF, hdF⟩ := HFhol z
  have hne := minus_w_ne z Hz
  refine ⟨_, PerronRemovable.is_Cderiv_congr _ (fun z' => (F z' - F w) * (z' - w)⁻¹) z _
    ‖z - w‖ (norm_pos_iff.2 hne) (fun z' hz' => rphi_off z' ?_)
    (CHoloCalculus.Cderiv_div (hdF.sub_const (F w)) ((hasDerivAt_id z).sub_const w) hne)⟩
  rintro rfl
  rw [← norm_neg, neg_sub] at hz'
  exact lt_irrefl _ hz'

end Removable

end TDLean.Spectral.CRemovableExt
