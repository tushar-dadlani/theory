/-
  TDLean.Constructive.CxPhaseHalf175 -- **the certified phase `B(175)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `203.212901750961`.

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


abbrev t175p : Q := ⟨175, 1, by decide⟩

/-- The phase datum at `t = 175`. -/
def ph175 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨122501, 16, by decide⟩, ⟨5405884527658583372007103, 604462909807314587353088, by decide⟩, ⟨5405884527658584580932923, 604462909807314587353088, by decide⟩, ⟨1, 350, by decide⟩, ⟨1727032185766677713779, 604462909807314587353088, by decide⟩, 86⟩

theorem ph175_ok : phOK t175p ph175 && decide (Q.Le ⟨508027, 2500, by decide⟩ (phBox t175p ph175).1) && decide (Q.Le (phBox t175p ph175).2 ⟨40643, 200, by decide⟩) = true := by
  decide +kernel

/-- **`B(175) ∈ [203.21080, 203.21500]`.** -/
theorem phase_half175 : R.Le (R.ofQ ⟨508027, 2500, by decide⟩) (phE (R.ofQ t175p)).im ∧ R.Le (phE (R.ofQ t175p)).im (R.ofQ ⟨40643, 200, by decide⟩) := by
  have h := ph175_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
