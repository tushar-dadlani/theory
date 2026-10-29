/-
  TDLean.Constructive.CxPhaseHalf119 -- **the certified phase `B(119)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `115.113038926516`.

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


abbrev t119p : Q := ⟨119, 1, by decide⟩

/-- The phase datum at `t = 119`. -/
def ph119 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨56645, 16, by decide⟩, ⟨4939652933744219071450561, 604462909807314587353088, by decide⟩, dy 9879305867488440560752763, ⟨1, 238, by decide⟩, ⟨2539745179655387884851, 604462909807314587353088, by decide⟩, 58⟩

theorem ph119_ok : phOK t119p ph119 && decide (Q.Le ⟨11511, 100, by decide⟩ (phBox t119p ph119).1) && decide (Q.Le (phBox t119p ph119).2 ⟨28779, 250, by decide⟩) = true := by
  decide +kernel

/-- **`B(119) ∈ [115.11000, 115.11600]`.** -/
theorem phase_half119 : R.Le (R.ofQ ⟨11511, 100, by decide⟩) (phE (R.ofQ t119p)).im ∧ R.Le (phE (R.ofQ t119p)).im (R.ofQ ⟨28779, 250, by decide⟩) := by
  have h := ph119_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
