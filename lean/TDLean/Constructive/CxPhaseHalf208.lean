/-
  TDLean.Constructive.CxPhaseHalf208 -- **the certified phase `B(208)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `259.572947740948`.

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


abbrev t208p : Q := ⟨208, 1, by decide⟩

/-- The phase datum at `t = 208`. -/
def ph208 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨173057, 16, by decide⟩, ⟨5614727567219733685226223, 604462909807314587353088, by decide⟩, ⟨5614727567219734894152043, 604462909807314587353088, by decide⟩, ⟨1, 416, by decide⟩, ⟨1453033042114932933433, 604462909807314587353088, by decide⟩, 103⟩

theorem ph208_ok : phOK t208p ph208 && decide (Q.Le ⟨162232, 625, by decide⟩ (phBox t208p ph208).1) && decide (Q.Le (phBox t208p ph208).2 ⟨2595747, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(208) ∈ [259.57120, 259.57470]`.** -/
theorem phase_half208 : R.Le (R.ofQ ⟨162232, 625, by decide⟩) (phE (R.ofQ t208p)).im ∧ R.Le (phE (R.ofQ t208p)).im (R.ofQ ⟨2595747, 10000, by decide⟩) := by
  have h := ph208_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
