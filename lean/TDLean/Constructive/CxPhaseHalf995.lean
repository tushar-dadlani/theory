/-
  TDLean.Constructive.CxPhaseHalf995 -- **the certified phase `B(199/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `87.282644065228`.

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


abbrev t995p : Q := ⟨199, 2, by decide⟩

/-- The phase datum at `t = 199/2`. -/
def ph995 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨19801, 8, by decide⟩, dy 9446602181185703569255063, ⟨590412636324106624194169, 75557863725914323419136, by decide⟩, ⟨1, 199, by decide⟩, ⟨3037476492167102191407, 604462909807314587353088, by decide⟩, 48⟩

theorem ph995_ok : phOK t995p ph995 && decide (Q.Le ⟨872791, 10000, by decide⟩ (phBox t995p ph995).1) && decide (Q.Le (phBox t995p ph995).2 ⟨436431, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(199/2) ∈ [87.27910, 87.28620]`.** -/
theorem phase_half995 : R.Le (R.ofQ ⟨872791, 10000, by decide⟩) (phE (R.ofQ t995p)).im ∧ R.Le (phE (R.ofQ t995p)).im (R.ofQ ⟨436431, 5000, by decide⟩) := by
  have h := ph995_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
