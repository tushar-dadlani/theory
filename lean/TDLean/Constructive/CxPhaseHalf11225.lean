/-
  TDLean.Constructive.CxPhaseHalf11225 -- **the certified phase `B(449/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `105.284009488488`.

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


abbrev t11225p : Q := ⟨449, 4, by decide⟩

/-- The phase datum at `t = 449/4`. -/
def ph11225 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨201605, 64, by decide⟩, dy 9738118145972667232678209, dy 9738118145972669650529849, ⟨2, 449, by decide⟩, ⟨2692467314495182857811, 604462909807314587353088, by decide⟩, 55⟩

theorem ph11225_ok : phOK t11225p ph11225 && decide (Q.Le ⟨1052809, 10000, by decide⟩ (phBox t11225p ph11225).1) && decide (Q.Le (phBox t11225p ph11225).2 ⟨131609, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(449/4) ∈ [105.28090, 105.28720]`.** -/
theorem phase_half11225 : R.Le (R.ofQ ⟨1052809, 10000, by decide⟩) (phE (R.ofQ t11225p)).im ∧ R.Le (phE (R.ofQ t11225p)).im (R.ofQ ⟨131609, 1250, by decide⟩) := by
  have h := ph11225_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
