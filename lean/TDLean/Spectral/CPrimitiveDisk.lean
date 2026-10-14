/-
  TDLean.Spectral.CPrimitiveDisk

  ORACLE: spectral-theory/CPrimitiveDisk.v

  What the Rocq file proves. A function holomorphic on the open disc `{|z| < R}` (and `CcontC`,
  i.e. continuous along every path in the whole plane) has a primitive there
  (`primitive_on_disk`): the segment-integral primitive `PrimE F 0` of `CGoursatExcept`, with
  the exceptional-point hypotheses discharged because `F` is holomorphic on all of the disc.
  Supporting lemmas: the disc is convex (`disk_convex`) and open (`disk_open`), and the ε–δ
  continuity of a function at a point where it has a derivative (`Cderiv_cont_w`).

  mathlib identifications. `disk R` is `Metric.ball 0 R` (`disk_eq_ball`); Rocq's `Convex`,
  `Open` are `Convex ℝ`, `IsOpen` (`CPrimConv.Convex_iff`, `Open_iff`), so `disk_convex`,
  `disk_open` are `convex_ball`, `isOpen_ball`. "Has a primitive on `U`" is mathlib's
  `Complex.IsExactOn F U`, and the theorem is mathlib's `DifferentiableOn.isExactOn_ball`
  (Morera's route through wedge integrals; `primitive_on_disk_mathlib`).

  Findings. All true as stated. The hypothesis `CcontC F` (continuity along paths far outside
  the disc) is an artifact of the Rocq integral, which needs a global continuity witness;
  `0 < R` is unnecessary too (the empty disc). Without either:
  `primitive_on_disk_holo` (holomorphic on the disc suffices). The header's plans (a
  holomorphic logarithm, Hadamard) are not in the file.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursatExcept
import TDLean.Spectral.CHoloCalculus
import Mathlib.Analysis.Complex.HasPrimitives

namespace TDLean.Spectral.CPrimitiveDisk

open Complex Metric TDLean.Spectral.CSegInt TDLean.Spectral.CPrimConv
  TDLean.Spectral.CGoursatExcept

/-- ORACLE: spectral-theory/CPrimitiveDisk.v : disk. The open disc `{|z| < R}`. -/
def disk (Rr : ℝ) (z : ℂ) : Prop := ‖z‖ < Rr

/-- Bridge: `disk R` is `Metric.ball 0 R`. -/
theorem disk_eq_ball (Rr : ℝ) : disk Rr = (· ∈ ball (0 : ℂ) Rr) := by
  funext z; simp [disk]

/-- ORACLE: spectral-theory/CPrimitiveDisk.v : disk_convex. -/
theorem disk_convex (Rr : ℝ) : Convex (disk Rr) := by
  rw [disk_eq_ball, Convex_iff]; exact convex_ball 0 Rr

/-- ORACLE: spectral-theory/CPrimitiveDisk.v : disk_open. -/
theorem disk_open (Rr : ℝ) : Open (disk Rr) := by
  rw [disk_eq_ball, Open_iff]; exact isOpen_ball

/-- ORACLE: spectral-theory/CPrimitiveDisk.v : Cderiv_cont_w. -/
theorem Cderiv_cont_w (F : ℂ → ℂ) (z d : ℂ) (hd : HasDerivAt F d z) (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps := by
  obtain ⟨del, hdel, H⟩ := Metric.continuousAt_iff.1 hd.continuousAt eps heps
  exact ⟨del, hdel, fun w hw => by simpa [dist_eq_norm] using H (by simpa [dist_eq_norm])⟩

/-- ORACLE: spectral-theory/CPrimitiveDisk.v : primitive_on_disk.
A function holomorphic on `{|z| < R}` (and `CcontC`) has a primitive there: `PrimE F 0`. -/
theorem primitive_on_disk (Rr : ℝ) (F : ℂ → ℂ) (HF : CcontC F) (hR : 0 < Rr)
    (Hhol : ∀ z, disk Rr z → ∃ d, HasDerivAt F d z) :
    ∃ G : ℂ → ℂ, ∀ z, disk Rr z → HasDerivAt G (F z) z := by
  have h0 : disk Rr 0 := by simpa [disk] using hR
  have hbd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - 0‖ < eta → ‖F w‖ ≤ M := by
    obtain ⟨d0, hd0⟩ := Hhol 0 h0
    obtain ⟨eta, heta, Hb⟩ := Cderiv_cont_w F 0 d0 hd0 1 one_pos
    refine ⟨‖F 0‖ + 1, eta, heta, fun w hw => ?_⟩
    have := Hb w hw
    linarith [norm_le_insert' (F w) (F 0)]
  exact ⟨PrimE F 0, fun z hz => PrimE_deriv (disk_convex Rr) (disk_open Rr) HF h0
    (fun z' hz' _ => Hhol z' hz') hbd (fun z' hz' => (Hhol z' hz').choose_spec.continuousAt)
    h0 z hz⟩

/-- mathlib's form: a function holomorphic on a disc has a primitive there
(`DifferentiableOn.isExactOn_ball`). -/
theorem primitive_on_disk_mathlib {F : ℂ → ℂ} {Rr : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 Rr)) : IsExactOn F (ball 0 Rr) :=
  hF.isExactOn_ball

/-- Finding: `primitive_on_disk` without `CcontC F` and without `0 < R`. -/
theorem primitive_on_disk_holo (Rr : ℝ) (F : ℂ → ℂ)
    (Hhol : ∀ z, disk Rr z → ∃ d, HasDerivAt F d z) :
    ∃ G : ℂ → ℂ, ∀ z, disk Rr z → HasDerivAt G (F z) z := by
  have hF : DifferentiableOn ℂ F (ball 0 Rr) := fun z hz =>
    (Hhol z (by simpa [disk] using hz)).choose_spec.differentiableAt.differentiableWithinAt
  obtain ⟨G, hG⟩ := primitive_on_disk_mathlib hF
  exact ⟨G, fun z hz => hG z (by simpa [disk] using hz)⟩

end TDLean.Spectral.CPrimitiveDisk
