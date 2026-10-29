/-
  TDLean.Constructive.CxPhaseHalf19225 -- **the certified phase `B(769/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `232.319167180806`.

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


abbrev t19225p : Q := ⟨769, 4, by decide⟩

/-- The phase datum at `t = 769/4`. -/
def ph19225 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨591365, 64, by decide⟩, ⟨5519535565215624908126711, 604462909807314587353088, by decide⟩, ⟨5519535565215626117052531, 604462909807314587353088, by decide⟩, ⟨2, 769, by decide⟩, ⟨786035821766996758031, 302231454903657293676544, by decide⟩, 95⟩

theorem ph19225_ok : phOK t19225p ph19225 && decide (Q.Le ⟨2323173, 10000, by decide⟩ (phBox t19225p ph19225).1) && decide (Q.Le (phBox t19225p ph19225).2 ⟨2323211, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(769/4) ∈ [232.31730, 232.32110]`.** -/
theorem phase_half19225 : R.Le (R.ofQ ⟨2323173, 10000, by decide⟩) (phE (R.ofQ t19225p)).im ∧ R.Le (phE (R.ofQ t19225p)).im (R.ofQ ⟨2323211, 10000, by decide⟩) := by
  have h := ph19225_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
