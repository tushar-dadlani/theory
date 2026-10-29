/-
  TDLean.Constructive.CxPhaseHalf78 -- **the certified phase `B(78)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `58.844143376972`.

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


abbrev t78p : Q := ⟨78, 1, by decide⟩

/-- The phase datum at `t = 78`. -/
def ph78 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨24337, 16, by decide⟩, dy 8857998206930400116718903, dy 8857998206930402534570543, ⟨1, 156, by decide⟩, dy 7749418341088913048239, 38⟩

theorem ph78_ok : phOK t78p ph78 && decide (Q.Le ⟨588397, 10000, by decide⟩ (phBox t78p ph78).1) && decide (Q.Le (phBox t78p ph78).2 ⟨294243, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(78) ∈ [58.83970, 58.84860]`.** -/
theorem phase_half78 : R.Le (R.ofQ ⟨588397, 10000, by decide⟩) (phE (R.ofQ t78p)).im ∧ R.Le (phE (R.ofQ t78p)).im (R.ofQ ⟨294243, 5000, by decide⟩) := by
  have h := ph78_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
