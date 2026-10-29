/-
  TDLean.Constructive.CxPhaseHalf895 -- **the certified phase `B(179/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `73.731575624440`.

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


abbrev t895p : Q := ⟨179, 2, by decide⟩

/-- The phase datum at `t = 179/2`. -/
def ph895 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨16021, 8, by decide⟩, dy 9190512910479421847327565, dy 9190512910479424265179205, ⟨1, 179, by decide⟩, dy 6753705268083556734637, 43⟩

theorem ph895_ok : phOK t895p ph895 && decide (Q.Le ⟨184319, 2500, by decide⟩ (phBox t895p ph895).1) && decide (Q.Le (phBox t895p ph895).2 ⟨184339, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(179/2) ∈ [73.72760, 73.73560]`.** -/
theorem phase_half895 : R.Le (R.ofQ ⟨184319, 2500, by decide⟩) (phE (R.ofQ t895p)).im ∧ R.Le (phE (R.ofQ t895p)).im (R.ofQ ⟨184339, 2500, by decide⟩) := by
  have h := ph895_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
