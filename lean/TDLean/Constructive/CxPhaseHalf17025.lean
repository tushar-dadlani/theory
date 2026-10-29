/-
  TDLean.Constructive.CxPhaseHalf17025 -- **the certified phase `B(681/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `195.344050778744`.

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


abbrev t17025p : Q := ⟨681, 4, by decide⟩

/-- The phase datum at `t = 681/4`. -/
def ph17025 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨463765, 64, by decide⟩, ⟨2686308775601502228505551, 302231454903657293676544, by decide⟩, ⟨2686308775601502832968461, 302231454903657293676544, by decide⟩, ⟨2, 681, by decide⟩, dy 3550432728098544112443, 84⟩

theorem ph17025_ok : phOK t17025p ph17025 && decide (Q.Le ⟨1953419, 10000, by decide⟩ (phBox t17025p ph17025).1) && decide (Q.Le (phBox t17025p ph17025).2 ⟨976731, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(681/4) ∈ [195.34190, 195.34620]`.** -/
theorem phase_half17025 : R.Le (R.ofQ ⟨1953419, 10000, by decide⟩) (phE (R.ofQ t17025p)).im ∧ R.Le (phE (R.ofQ t17025p)).im (R.ofQ ⟨976731, 5000, by decide⟩) := by
  have h := ph17025_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
