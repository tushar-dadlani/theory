/-
  TDLean.Constructive.CxPhaseHalf95 -- **the certified phase `B(95)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `81.119266277832`.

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


abbrev t95p : Q := ⟨95, 1, by decide⟩

/-- The phase datum at `t = 95`. -/
def ph95 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨36101, 16, by decide⟩, dy 9334705148246636809213481, dy 9334705148246639227065121, ⟨1, 190, by decide⟩, dy 6362708721316872106977, 46⟩

theorem ph95_ok : phOK t95p ph95 && decide (Q.Le ⟨162231, 2000, by decide⟩ (phBox t95p ph95).1) && decide (Q.Le (phBox t95p ph95).2 ⟨81123, 1000, by decide⟩) = true := by
  decide +kernel

/-- **`B(95) ∈ [81.11550, 81.12300]`.** -/
theorem phase_half95 : R.Le (R.ofQ ⟨162231, 2000, by decide⟩) (phE (R.ofQ t95p)).im ∧ R.Le (phE (R.ofQ t95p)).im (R.ofQ ⟨81123, 1000, by decide⟩) := by
  have h := ph95_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
