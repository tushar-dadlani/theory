/-
  TDLean.Constructive.CxPhaseHalf20525 -- **the certified phase `B(821/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `254.770055793658`.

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


abbrev t20525p : Q := ⟨821, 4, by decide⟩

/-- The phase datum at `t = 821/4`. -/
def ph20525 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨674045, 64, by decide⟩, dy 11197275334219609413213475, dy 11197275334219611831065115, ⟨2, 821, by decide⟩, ⟨1472501130601664748249, 604462909807314587353088, by decide⟩, 101⟩

theorem ph20525_ok : phOK t20525p ph20525 && decide (Q.Le ⟨2547683, 10000, by decide⟩ (phBox t20525p ph20525).1) && decide (Q.Le (phBox t20525p ph20525).2 ⟨1273859, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(821/4) ∈ [254.76830, 254.77180]`.** -/
theorem phase_half20525 : R.Le (R.ofQ ⟨2547683, 10000, by decide⟩) (phE (R.ofQ t20525p)).im ∧ R.Le (phE (R.ofQ t20525p)).im (R.ofQ ⟨1273859, 5000, by decide⟩) := by
  have h := ph20525_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
