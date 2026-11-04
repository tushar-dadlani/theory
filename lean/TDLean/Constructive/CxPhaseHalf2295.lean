/-
  TDLean.Constructive.CxPhaseHalf2295 -- **the certified phase `B(459/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `297.731597174979`.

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


abbrev t2295p : Q := ⟨459, 2, by decide⟩

/-- The phase datum at `t = 459/2`. -/
def ph2295 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨105341, 8, by decide⟩, ⟨5733642870996604660554351, 604462909807314587353088, by decide⟩, ⟨5733642870996605869480171, 604462909807314587353088, by decide⟩, ⟨1, 459, by decide⟩, dy 2633821147914825691379, 113⟩

theorem ph2295_ok : phOK t2295p ph2295 && decide (Q.Le ⟨29773, 100, by decide⟩ (phBox t2295p ph2295).1) && decide (Q.Le (phBox t2295p ph2295).2 ⟨744333, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(459/2) ∈ [297.73000, 297.73320]`.** -/
theorem phase_half2295 : R.Le (R.ofQ ⟨29773, 100, by decide⟩) (phE (R.ofQ t2295p)).im ∧ R.Le (phE (R.ofQ t2295p)).im (R.ofQ ⟨744333, 2500, by decide⟩) := by
  have h := ph2295_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
