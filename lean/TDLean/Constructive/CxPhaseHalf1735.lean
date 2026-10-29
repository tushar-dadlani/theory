/-
  TDLean.Constructive.CxPhaseHalf1735 -- **the certified phase `B(347/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `200.720952842258`.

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


abbrev t1735p : Q := ⟨347, 2, by decide⟩

/-- The phase datum at `t = 347/2`. -/
def ph1735 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨60205, 8, by decide⟩, dy 10790955454210749150730801, dy 10790955454210751568582441, ⟨1, 347, by decide⟩, dy 3483926434901349558071, 85⟩

theorem ph1735_ok : phOK t1735p ph1735 && decide (Q.Le ⟨2007189, 10000, by decide⟩ (phBox t1735p ph1735).1) && decide (Q.Le (phBox t1735p ph1735).2 ⟨2007231, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(347/2) ∈ [200.71890, 200.72310]`.** -/
theorem phase_half1735 : R.Le (R.ofQ ⟨2007189, 10000, by decide⟩) (phE (R.ofQ t1735p)).im ∧ R.Le (phE (R.ofQ t1735p)).im (R.ofQ ⟨2007231, 10000, by decide⟩) := by
  have h := ph1735_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
