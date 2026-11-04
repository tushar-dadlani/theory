/-
  TDLean.Constructive.CxPhaseHalf23175 -- **the certified phase `B(927/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `301.784865223319`.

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


abbrev t23175p : Q := ⟨927, 4, by decide⟩

/-- The phase datum at `t = 927/4`. -/
def ph23175 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨859333, 64, by decide⟩, dy 11490874614697866327139937, dy 11490874614697868744991577, ⟨2, 927, by decide⟩, ⟨652062537137398627277, 302231454903657293676544, by decide⟩, 114⟩

theorem ph23175_ok : phOK t23175p ph23175 && decide (Q.Le ⟨3017833, 10000, by decide⟩ (phBox t23175p ph23175).1) && decide (Q.Le (phBox t23175p ph23175).2 ⟨603573, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(927/4) ∈ [301.78330, 301.78650]`.** -/
theorem phase_half23175 : R.Le (R.ofQ ⟨3017833, 10000, by decide⟩) (phE (R.ofQ t23175p)).im ∧ R.Le (phE (R.ofQ t23175p)).im (R.ofQ ⟨603573, 2000, by decide⟩) := by
  have h := ph23175_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
