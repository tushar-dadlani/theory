/-
  TDLean.Constructive.CxPhaseHalf75 -- **the certified phase `B(75)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `55.095215142354`.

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


abbrev t75p : Q := ⟨75, 1, by decide⟩

/-- The phase datum at `t = 75`. -/
def ph75 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨22501, 16, by decide⟩, ⟨4381586197382532337869835, 604462909807314587353088, by decide⟩, ⟨4381586197382533546795655, 604462909807314587353088, by decide⟩, ⟨1, 150, by decide⟩, dy 8059386067200479321085, 36⟩

theorem ph75_ok : phOK t75p ph75 && decide (Q.Le ⟨110181, 2000, by decide⟩ (phBox t75p ph75).1) && decide (Q.Le (phBox t75p ph75).2 ⟨550999, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(75) ∈ [55.09050, 55.09990]`.** -/
theorem phase_half75 : R.Le (R.ofQ ⟨110181, 2000, by decide⟩) (phE (R.ofQ t75p)).im ∧ R.Le (phE (R.ofQ t75p)).im (R.ofQ ⟨550999, 10000, by decide⟩) := by
  have h := ph75_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
