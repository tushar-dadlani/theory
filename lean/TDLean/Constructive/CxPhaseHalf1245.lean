/-
  TDLean.Constructive.CxPhaseHalf1245 -- **the certified phase `B(249/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `123.263990364041`.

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


abbrev t1245p : Q := ⟨249, 2, by decide⟩

/-- The phase datum at `t = 249/2`. -/
def ph1245 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨31001, 8, by decide⟩, dy 9988547934931215342115133, dy 9988547934931217759966773, ⟨1, 249, by decide⟩, dy 4855097671410343975443, 61⟩

theorem ph1245_ok : phOK t1245p ph1245 && decide (Q.Le ⟨1232611, 10000, by decide⟩ (phBox t1245p ph1245).1) && decide (Q.Le (phBox t1245p ph1245).2 ⟨1232669, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(249/2) ∈ [123.26110, 123.26690]`.** -/
theorem phase_half1245 : R.Le (R.ofQ ⟨1232611, 10000, by decide⟩) (phE (R.ofQ t1245p)).im ∧ R.Le (phE (R.ofQ t1245p)).im (R.ofQ ⟨1232669, 10000, by decide⟩) := by
  have h := ph1245_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
