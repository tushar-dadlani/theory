/-
  TDLean.Constructive.CxPhaseHalf19725 -- **the certified phase `B(789/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `240.903672839622`.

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


abbrev t19725p : Q := ⟨789, 4, by decide⟩

/-- The phase datum at `t = 789/4`. -/
def ph19725 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨622525, 64, by decide⟩, ⟨10840966710401902030573, 1180591620717411303424, by decide⟩, ⟨1387643738931443762144799, 151115727451828646838272, by decide⟩, ⟨2, 789, by decide⟩, ⟨383055522912742734839, 151115727451828646838272, by decide⟩, 97⟩

theorem ph19725_ok : phOK t19725p ph19725 && decide (Q.Le ⟨1204509, 5000, by decide⟩ (phBox t19725p ph19725).1) && decide (Q.Le (phBox t19725p ph19725).2 ⟨481811, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(789/4) ∈ [240.90180, 240.90550]`.** -/
theorem phase_half19725 : R.Le (R.ofQ ⟨1204509, 5000, by decide⟩) (phE (R.ofQ t19725p)).im ∧ R.Le (phE (R.ofQ t19725p)).im (R.ofQ ⟨481811, 2000, by decide⟩) := by
  have h := ph19725_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
