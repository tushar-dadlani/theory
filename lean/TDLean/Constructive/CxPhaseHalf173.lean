/-
  TDLean.Constructive.CxPhaseHalf173 -- **the certified phase `B(173)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `199.891741409459`.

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


abbrev t173p : Q := ⟨173, 1, by decide⟩

/-- The phase datum at `t = 173`. -/
def ph173 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨119717, 16, by decide⟩, ⟨5391988790338864635120399, 604462909807314587353088, by decide⟩, ⟨5391988790338865844046219, 604462909807314587353088, by decide⟩, ⟨1, 346, by decide⟩, dy 3493995530456072279819, 85⟩

theorem ph173_ok : phOK t173p ph173 && decide (Q.Le ⟨124931, 625, by decide⟩ (phBox t173p ph173).1) && decide (Q.Le (phBox t173p ph173).2 ⟨999469, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(173) ∈ [199.88960, 199.89380]`.** -/
theorem phase_half173 : R.Le (R.ofQ ⟨124931, 625, by decide⟩) (phE (R.ofQ t173p)).im ∧ R.Le (phE (R.ofQ t173p)).im (R.ofQ ⟨999469, 5000, by decide⟩) := by
  have h := ph173_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
