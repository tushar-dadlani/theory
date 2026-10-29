/-
  TDLean.Constructive.CxPhaseHalf186 -- **the certified phase `B(186)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `221.680182459243`.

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


abbrev t186p : Q := ⟨186, 1, by decide⟩

/-- The phase datum at `t = 186`. -/
def ph186 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨138385, 16, by decide⟩, dy 10959161850481832312310927, ⟨1369895231310229341270321, 151115727451828646838272, by decide⟩, ⟨1, 372, by decide⟩, dy 3249792762418165115821, 92⟩

theorem ph186_ok : phOK t186p ph186 && decide (Q.Le ⟨1108391, 5000, by decide⟩ (phBox t186p ph186).1) && decide (Q.Le (phBox t186p ph186).2 ⟨2216821, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(186) ∈ [221.67820, 221.68210]`.** -/
theorem phase_half186 : R.Le (R.ofQ ⟨1108391, 5000, by decide⟩) (phE (R.ofQ t186p)).im ∧ R.Le (phE (R.ofQ t186p)).im (R.ofQ ⟨2216821, 10000, by decide⟩) := by
  have h := ph186_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
