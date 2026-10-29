/-
  TDLean.Constructive.CxPhaseHalf14575 -- **the certified phase `B(583/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `155.853735785912`.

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


abbrev t14575p : Q := ⟨583, 4, by decide⟩

/-- The phase datum at `t = 583/4`. -/
def ph14575 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨339893, 64, by decide⟩, dy 10369564914422068005362631, dy 10369564914422070423214271, ⟨2, 583, by decide⟩, ⟨518405264671648177595, 151115727451828646838272, by decide⟩, 71⟩

theorem ph14575_ok : phOK t14575p ph14575 && decide (Q.Le ⟨1558513, 10000, by decide⟩ (phBox t14575p ph14575).1) && decide (Q.Le (phBox t14575p ph14575).2 ⟨779281, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(583/4) ∈ [155.85130, 155.85620]`.** -/
theorem phase_half14575 : R.Le (R.ofQ ⟨1558513, 10000, by decide⟩) (phE (R.ofQ t14575p)).im ∧ R.Le (phE (R.ofQ t14575p)).im (R.ofQ ⟨779281, 5000, by decide⟩) := by
  have h := ph14575_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
