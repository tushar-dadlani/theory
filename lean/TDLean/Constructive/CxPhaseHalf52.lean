/-
  TDLean.Constructive.CxPhaseHalf52 -- **the certified phase `B(52)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `28.558439514368`.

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


abbrev t52p : Q := ⟨52, 1, by decide⟩

/-- The phase datum at `t = 52`. -/
def ph52 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨10817, 16, by decide⟩, dy 7877705822043515203623261, dy 7877705822043517621474901, ⟨1, 104, by decide⟩, dy 11623928503384894224599, 25⟩

theorem ph52_ok : phOK t52p ph52 && decide (Q.Le ⟨142759, 5000, by decide⟩ (phBox t52p ph52).1) && decide (Q.Le (phBox t52p ph52).2 ⟨285651, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(52) ∈ [28.55180, 28.56510]`.** -/
theorem phase_half52 : R.Le (R.ofQ ⟨142759, 5000, by decide⟩) (phE (R.ofQ t52p)).im ∧ R.Le (phE (R.ofQ t52p)).im (R.ofQ ⟨285651, 10000, by decide⟩) := by
  have h := ph52_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
