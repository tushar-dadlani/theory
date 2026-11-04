/-
  TDLean.Constructive.CxPhaseHalf2095 -- **the certified phase `B(419/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `262.200384896196`.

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


abbrev t2095p : Q := ⟨419, 2, by decide⟩

/-- The phase datum at `t = 419/2`. -/
def ph2095 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨87781, 8, by decide⟩, dy 11246828893753551901905903, dy 11246828893753554319757543, ⟨1, 419, by decide⟩, ⟨1442629503896047151163, 604462909807314587353088, by decide⟩, 103⟩

theorem ph2095_ok : phOK t2095p ph2095 && decide (Q.Le ⟨1310993, 5000, by decide⟩ (phBox t2095p ph2095).1) && decide (Q.Le (phBox t2095p ph2095).2 ⟨2622021, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(419/2) ∈ [262.19860, 262.20210]`.** -/
theorem phase_half2095 : R.Le (R.ofQ ⟨1310993, 5000, by decide⟩) (phE (R.ofQ t2095p)).im ∧ R.Le (phE (R.ofQ t2095p)).im (R.ofQ ⟨2622021, 10000, by decide⟩) := by
  have h := ph2095_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
