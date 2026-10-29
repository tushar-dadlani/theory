/-
  TDLean.Constructive.CxPhaseHalf10575 -- **the certified phase `B(423/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `96.010813688996`.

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


abbrev t10575p : Q := ⟨423, 4, by decide⟩

/-- The phase datum at `t = 423/4`. -/
def ph10575 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨178933, 64, by decide⟩, dy 9593894621424220431647121, dy 9593894621424222849498761, ⟨2, 423, by decide⟩, dy 5715918728738422728583, 51⟩

theorem ph10575_ok : phOK t10575p ph10575 && decide (Q.Le ⟨480037, 5000, by decide⟩ (phBox t10575p ph10575).1) && decide (Q.Le (phBox t10575p ph10575).2 ⟨480071, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(423/4) ∈ [96.00740, 96.01420]`.** -/
theorem phase_half10575 : R.Le (R.ofQ ⟨480037, 5000, by decide⟩) (phE (R.ofQ t10575p)).im ∧ R.Le (phE (R.ofQ t10575p)).im (R.ofQ ⟨480071, 5000, by decide⟩) := by
  have h := ph10575_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
