/-
  TDLean.Constructive.CxPhaseHalf15325 -- **the certified phase `B(613/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `167.738601985949`.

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


abbrev t15325p : Q := ⟨613, 4, by decide⟩

/-- The phase datum at `t = 613/4`. -/
def ph15325 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨375773, 64, by decide⟩, ⟨2622721477510886321910761, 302231454903657293676544, by decide⟩, ⟨2622721477510886926373671, 302231454903657293676544, by decide⟩, ⟨2, 613, by decide⟩, dy 3944279053949966908617, 75⟩

theorem ph15325_ok : phOK t15325p ph15325 && decide (Q.Le ⟨838681, 5000, by decide⟩ (phBox t15325p ph15325).1) && decide (Q.Le (phBox t15325p ph15325).2 ⟨167741, 1000, by decide⟩) = true := by
  decide +kernel

/-- **`B(613/4) ∈ [167.73620, 167.74100]`.** -/
theorem phase_half15325 : R.Le (R.ofQ ⟨838681, 5000, by decide⟩) (phE (R.ofQ t15325p)).im ∧ R.Le (phE (R.ofQ t15325p)).im (R.ofQ ⟨167741, 1000, by decide⟩) := by
  have h := ph15325_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
