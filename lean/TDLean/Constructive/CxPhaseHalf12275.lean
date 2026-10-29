/-
  TDLean.Constructive.CxPhaseHalf12275 -- **the certified phase `B(491/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `120.657065382135`.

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


abbrev t12275p : Q := ⟨491, 4, by decide⟩

/-- The phase datum at `t = 491/4`. -/
def ph12275 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨241085, 64, by decide⟩, dy 9954321509799288885836761, dy 9954321509799291303688401, ⟨2, 491, by decide⟩, dy 4924314189580942074849, 60⟩

theorem ph12275_ok : phOK t12275p ph12275 && decide (Q.Le ⟨603271, 5000, by decide⟩ (phBox t12275p ph12275).1) && decide (Q.Le (phBox t12275p ph12275).2 ⟨6033, 50, by decide⟩) = true := by
  decide +kernel

/-- **`B(491/4) ∈ [120.65420, 120.66000]`.** -/
theorem phase_half12275 : R.Le (R.ofQ ⟨603271, 5000, by decide⟩) (phE (R.ofQ t12275p)).im ∧ R.Le (phE (R.ofQ t12275p)).im (R.ofQ ⟨6033, 50, by decide⟩) := by
  have h := ph12275_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
