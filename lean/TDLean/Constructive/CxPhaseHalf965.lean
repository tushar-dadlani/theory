/-
  TDLean.Constructive.CxPhaseHalf965 -- **the certified phase `B(193/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `83.162125601590`.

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


abbrev t965p : Q := ⟨193, 2, by decide⟩

/-- The phase datum at `t = 193/2`. -/
def ph965 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨18625, 8, by decide⟩, dy 9372582461331462941024935, dy 9372582461331465358876575, ⟨1, 193, by decide⟩, dy 6263808297255543240633, 47⟩

theorem ph965_ok : phOK t965p ph965 && decide (Q.Le ⟨166317, 2000, by decide⟩ (phBox t965p ph965).1) && decide (Q.Le (phBox t965p ph965).2 ⟨415829, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(193/2) ∈ [83.15850, 83.16580]`.** -/
theorem phase_half965 : R.Le (R.ofQ ⟨166317, 2000, by decide⟩) (phE (R.ofQ t965p)).im ∧ R.Le (phE (R.ofQ t965p)).im (R.ofQ ⟨415829, 5000, by decide⟩) := by
  have h := ph965_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
