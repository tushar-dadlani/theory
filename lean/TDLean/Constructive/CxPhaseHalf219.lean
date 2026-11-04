/-
  TDLean.Constructive.CxPhaseHalf219 -- **the certified phase `B(219)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `278.963972724033`.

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


abbrev t219p : Q := ⟨219, 1, by decide⟩

/-- The phase datum at `t = 219`. -/
def ph219 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨191845, 16, by decide⟩, ⟨1419256896338644355654015, 151115727451828646838272, by decide⟩, dy 11354055170709157263083761, ⟨1, 438, by decide⟩, ⟨690024953815619310397, 302231454903657293676544, by decide⟩, 108⟩

theorem ph219_ok : phOK t219p ph219 && decide (Q.Le ⟨2789623, 10000, by decide⟩ (phBox t219p ph219).1) && decide (Q.Le (phBox t219p ph219).2 ⟨2789657, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(219) ∈ [278.96230, 278.96570]`.** -/
theorem phase_half219 : R.Le (R.ofQ ⟨2789623, 10000, by decide⟩) (phE (R.ofQ t219p)).im ∧ R.Le (phE (R.ofQ t219p)).im (R.ofQ ⟨2789657, 10000, by decide⟩) := by
  have h := ph219_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
