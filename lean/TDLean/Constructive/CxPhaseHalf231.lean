/-
  TDLean.Constructive.CxPhaseHalf231 -- **the certified phase `B(231)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `300.432557000122`.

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


abbrev t231p : Q := ⟨231, 1, by decide⟩

/-- The phase datum at `t = 231`. -/
def ph231 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨213445, 16, by decide⟩, dy 11483037199899824694306729, ⟨5741518599949913556079185, 604462909807314587353088, by decide⟩, ⟨1, 462, by decide⟩, ⟨163544904173799533827, 75557863725914323419136, by decide⟩, 114⟩

theorem ph231_ok : phOK t231p ph231 && decide (Q.Le ⟨300431, 1000, by decide⟩ (phBox t231p ph231).1) && decide (Q.Le (phBox t231p ph231).2 ⟨1502171, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(231) ∈ [300.43100, 300.43420]`.** -/
theorem phase_half231 : R.Le (R.ofQ ⟨300431, 1000, by decide⟩) (phE (R.ofQ t231p)).im ∧ R.Le (phE (R.ofQ t231p)).im (R.ofQ ⟨1502171, 5000, by decide⟩) := by
  have h := ph231_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
