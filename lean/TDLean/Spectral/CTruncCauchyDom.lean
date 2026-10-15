/-
  TDLean.Spectral.CTruncCauchyDom

  ORACLE: spectral-theory/CTruncCauchyDom.v

  WHAT THE ROCQ FILE PROVES. The truncated Cauchy formula of `CTruncCauchy.trunc_cauchy`
  (arc `|z| = R`, `arg z ∈ [−α, α]`, then the chord back, `π/2 < α < π`) with the quotient
  interface discharged by `φ := rphi F 0 dF` (`CRemovableExt`):
    `F` ε–δ continuous everywhere, holomorphic on an open convex `U ∋ 0` (containing the
    contour) off `0`, and `F'(0) = dF`  ⟹  `∫_arc F(z)/z dz + ∫_chord F(z)/z dz = F(0)·2πi`
  (`trunc_cauchy_dom`). Helpers: `rphi_holo_off_gen` (`rphi F w dw` is holomorphic off `w`
  wherever `F` is) and `Cminus_C0_r` (`z − 0 = z`). All 3 Rocq results are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`, `mkC a b` is
  `⟨a, b⟩`; `arc`, `arc'`, `seg`, `seg'`, `pathint` are `CPathIntegral`'s; `Convex`, `Open` are
  `CPrimConv`'s (= mathlib's `Convex ℝ`, `IsOpen`); `rphi` is `CRemovableExt.rphi`
  (`= dslope F w`, `rphi_eq_dslope`). Lean's `pathint` carries no continuity witness, so the
  Rocq witnesses `HcC`, `HfaF`, `HfcF` are dropped (as in `CTruncCauchy.trunc_cauchy`).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `differentiableOn_of_dom`: the holomorphy hypotheses of `trunc_cauchy_dom` say exactly
    `DifferentiableOn ℂ F {z | U z}`, so the theorem is an instance of the unconditional
    `CTruncCauchy.trunc_cauchy_unconditional` (= `TDLean.Newman.trunc_cauchy`), which needs no
    global continuity of `F`.
  * `rphi_holo_off_gen_dslope`: `rphi_holo_off_gen` for mathlib's `dslope F w`.

  FINDINGS. All true as stated, nothing vacuous. The hypothesis `Fptc` (ε–δ continuity of `F`
  at every point of `ℂ`, not only on `U`) is an artifact of the Rocq interface
  (`CcontC` of `φ`); the witnesses `HcC`, `HfaF`, `HfcF` are not needed.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.CGoursatExcept
import TDLean.Spectral.CRemovableExt
import TDLean.Spectral.CRemovableExtDom
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.CTruncWind
import TDLean.Spectral.CTruncCauchy

namespace TDLean.Spectral.CTruncCauchyDom

open Complex Set TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CPrimConv TDLean.Spectral.CRemovableExt TDLean.Spectral.CRemovableExtDom

/-- ORACLE: spectral-theory/CTruncCauchyDom.v : rphi_holo_off_gen.
`rphi F w dw` is holomorphic off `w` on any set where `F` is. -/
theorem rphi_holo_off_gen (F : ℂ → ℂ) (w dw : ℂ) (U : ℂ → Prop)
    (Fholo : ∀ z, U z → z ≠ w → ∃ d, HasDerivAt F d z) :
    ∀ z, U z → z ≠ w → ∃ d, HasDerivAt (rphi F w dw) d z := by
  intro z HUz Hz
  obtain ⟨dF, hdF⟩ := Fholo z HUz Hz
  have hne := minus_ne z w Hz
  refine ⟨_, PerronRemovable.is_Cderiv_congr _ (fun z' => (F z' - F w) * (z' - w)⁻¹) z _
    ‖z - w‖ (norm_pos_iff.2 hne) (fun z' hz' => rphi_off z' ?_)
    (CHoloCalculus.Cderiv_div (hdF.sub_const (F w)) ((hasDerivAt_id z).sub_const w) hne)⟩
  rintro rfl
  rw [← norm_neg, neg_sub] at hz'
  exact lt_irrefl _ hz'

/-- `rphi_holo_off_gen` for mathlib's `dslope`: `dslope F w` is differentiable at every
`z ≠ w` where `F` is. -/
theorem rphi_holo_off_gen_dslope {F : ℂ → ℂ} {w z : ℂ} (hz : z ≠ w)
    (hF : DifferentiableAt ℂ F z) : DifferentiableAt ℂ (dslope F w) z :=
  (differentiableAt_dslope_of_ne hz).2 hF

/-- ORACLE: spectral-theory/CTruncCauchyDom.v : Cminus_C0_r. -/
theorem Cminus_C0_r (z : ℂ) : z - 0 = z := sub_zero z

/-- ORACLE: spectral-theory/CTruncCauchyDom.v : trunc_cauchy_dom.
The truncated Cauchy formula `∫_arc F(z)/z + ∫_chord F(z)/z = F(0)·2πi` for `F` continuous,
holomorphic on `U` off `0` and differentiable at `0`. (Rocq witnesses `HcC`, `HfaF`, `HfcF`
dropped: Lean's `pathint` takes none.) -/
theorem trunc_cauchy_dom (Rr alpha : ℝ) (U : ℂ → Prop) (F : ℂ → ℂ) (dF : ℂ) (HR : 0 < Rr)
    (Halpha : Real.pi / 2 < alpha ∧ alpha < Real.pi) (HUc : Convex U) (HUo : Open U)
    (HU0 : U 0) (HarcU : ∀ s, -alpha ≤ s ∧ s ≤ alpha → U (arc Rr s))
    (HchordU : ∀ s, 0 ≤ s ∧ s ≤ 1 → U (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
      ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ s))
    (HdF : HasDerivAt F dF 0)
    (Fptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (Fholo : ∀ z, U z → z ≠ 0 → ∃ d, HasDerivAt F d z) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * z⁻¹) (-alpha) alpha
      + pathint (seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
                    ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩)
          (seg' ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
                ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩) (fun z => F z * z⁻¹) 0 1
      = F 0 * ⟨0, 2 * Real.pi⟩ := by
  have hcos := CTruncWind.cos_neg_on_quad2 alpha Halpha
  have Harc_ne : ∀ s, arc Rr s ≠ 0 := fun s h => by
    have := Cmod_arc Rr s HR.le
    rw [← arc_eq_circleMap, h, norm_zero] at this; linarith
  have Hchord_ne : ∀ s, seg ⟨Rr * Real.cos alpha, Rr * Real.sin alpha⟩
      ⟨Rr * Real.cos alpha, -(Rr * Real.sin alpha)⟩ s ≠ 0 := fun s h => by
    have := congrArg re h
    simp only [seg, add_re, mul_re, ofReal_re, ofReal_im, sub_re, sub_im, zero_re] at this
    have : Rr * Real.cos alpha = 0 := by linarith
    exact (mul_ne_zero HR.ne' hcos.ne) this
  refine CTruncCauchy.trunc_cauchy (z0 := 0) (phi := rphi F 0 dF) HR Halpha HUc HUo HU0
    HarcU HchordU HU0 (rphi_cc_dom HdF Fptc) (fun s => ?_) (fun s => ?_)
    (rphi_holo_off_gen F 0 dF U Fholo) (rphi_bd HdF) (fun z _ => ?_)
  · rw [rphi_off _ (Harc_ne s), Cminus_C0_r]
  · rw [rphi_off _ (Hchord_ne s), Cminus_C0_r]
  · exact (CPtcontPath.ptcont_hyp_iff _ z).1 (rphi_ptcont_dom HdF Fptc z)

/-- The holomorphy hypotheses of `trunc_cauchy_dom` say exactly that `F` is differentiable on
`U` (so the theorem is an instance of `CTruncCauchy.trunc_cauchy_unconditional`). -/
theorem differentiableOn_of_dom {U : ℂ → Prop} {F : ℂ → ℂ} {dF : ℂ}
    (HdF : HasDerivAt F dF 0) (Fholo : ∀ z, U z → z ≠ 0 → ∃ d, HasDerivAt F d z) :
    DifferentiableOn ℂ F {z | U z} := by
  intro z hz
  by_cases h0 : z = 0
  · subst h0; exact HdF.differentiableAt.differentiableWithinAt
  · obtain ⟨d, hd⟩ := Fholo z hz h0
    exact hd.differentiableAt.differentiableWithinAt

/-- Conversely, `DifferentiableOn ℂ F {z | U z}` with `U` open gives the hypotheses `HdF`
(at `0 ∈ U`) and `Fholo`. -/
theorem dom_of_differentiableOn {U : ℂ → Prop} {F : ℂ → ℂ} (HUo : IsOpen {z | U z})
    (HU0 : U 0) (hF : DifferentiableOn ℂ F {z | U z}) :
    HasDerivAt F (deriv F 0) 0 ∧ ∀ z, U z → z ≠ 0 → ∃ d, HasDerivAt F d z :=
  ⟨(hF.differentiableAt (HUo.mem_nhds HU0)).hasDerivAt, fun _ hz _ =>
    ⟨_, (hF.differentiableAt (HUo.mem_nhds hz)).hasDerivAt⟩⟩

end TDLean.Spectral.CTruncCauchyDom
