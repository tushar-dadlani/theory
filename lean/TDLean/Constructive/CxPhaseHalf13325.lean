/-
  TDLean.Constructive.CxPhaseHalf13325 -- **the certified phase `B(533/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `136.479776565966`.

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


abbrev t13325p : Q := ⟨533, 4, by decide⟩

/-- The phase datum at `t = 533/4`. -/
def ph13325 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨284093, 64, by decide⟩, ⟨1269096149849186218878787, 151115727451828646838272, by decide⟩, ⟨634548074924593260555121, 75557863725914323419136, by decide⟩, ⟨2, 533, by decide⟩, ⟨1134071431268843190511, 302231454903657293676544, by decide⟩, 65⟩

theorem ph13325_ok : phOK t13325p ph13325 && decide (Q.Le ⟨1364771, 10000, by decide⟩ (phBox t13325p ph13325).1) && decide (Q.Le (phBox t13325p ph13325).2 ⟨54593, 400, by decide⟩) = true := by
  decide +kernel

/-- **`B(533/4) ∈ [136.47710, 136.48250]`.** -/
theorem phase_half13325 : R.Le (R.ofQ ⟨1364771, 10000, by decide⟩) (phE (R.ofQ t13325p)).im ∧ R.Le (phE (R.ofQ t13325p)).im (R.ofQ ⟨54593, 400, by decide⟩) := by
  have h := ph13325_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
