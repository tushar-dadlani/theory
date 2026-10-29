/-
  TDLean.Constructive.CxPhaseHalf605 -- **the certified phase `B(121/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `37.869580543020`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx

-- Synchronous elaboration: with `Elab.async` each `decide +kernel` theorem is slower by ~0.3 s per
-- preceding theorem in the file (quadratic); see W575.
set_option Elab.async false
set_option linter.style.longLine false


abbrev t605p : Q := ⟨121, 2, by decide⟩

/-- The phase datum at `t = 121/2`. -/
def ph605 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨7321, 8, by decide⟩, ⟨1030467313377956417008647, 151115727451828646838272, by decide⟩, ⟨515233656688978359620051, 75557863725914323419136, by decide⟩, ⟨1, 121, by decide⟩, ⟨4995447508219594827535, 604462909807314587353088, by decide⟩, 29⟩

theorem ph605_ok : phOK t605p ph605 && decide (Q.Le ⟨189319, 5000, by decide⟩ (phBox t605p ph605).1) && decide (Q.Le (phBox t605p ph605).2 ⟨189377, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(121/2) ∈ [37.86380, 37.87540]`.** -/
theorem phase_half605 : R.Le (R.ofQ ⟨189319, 5000, by decide⟩) (phE (R.ofQ t605p)).im ∧ R.Le (phE (R.ofQ t605p)).im (R.ofQ ⟨189377, 5000, by decide⟩) := by
  have h := ph605_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
