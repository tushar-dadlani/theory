/-
  TDLean.Constructive.CxPhaseHalf855 -- **the certified phase `B(171/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `68.464324354144`.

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


abbrev t855p : Q := ⟨171, 2, by decide⟩

/-- The phase datum at `t = 171/2`. -/
def ph855 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨14621, 8, by decide⟩, dy 9079966907778694468143237, dy 9079966907778696885994877, ⟨1, 171, by decide⟩, dy 7069661045173227391671, 41⟩

theorem ph855_ok : phOK t855p ph855 && decide (Q.Le ⟨342301, 5000, by decide⟩ (phBox t855p ph855).1) && decide (Q.Le (phBox t855p ph855).2 ⟨136937, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(171/2) ∈ [68.46020, 68.46850]`.** -/
theorem phase_half855 : R.Le (R.ofQ ⟨342301, 5000, by decide⟩) (phE (R.ofQ t855p)).im ∧ R.Le (phE (R.ofQ t855p)).im (R.ofQ ⟨136937, 2000, by decide⟩) := by
  have h := ph855_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
