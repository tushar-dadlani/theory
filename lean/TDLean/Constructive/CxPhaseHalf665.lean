/-
  TDLean.Constructive.CxPhaseHalf665 -- **the certified phase `B(133/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `44.807672706833`.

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


abbrev t665p : Q := ⟨133, 2, by decide⟩

/-- The phase datum at `t = 133/2`. -/
def ph665 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨8845, 8, by decide⟩, dy 8472352904021646840874705, dy 8472352904021649258726345, ⟨1, 133, by decide⟩, ⟨1136187066978357269083, 151115727451828646838272, by decide⟩, 32⟩

theorem ph665_ok : phOK t665p ph665 && decide (Q.Le ⟨56003, 1250, by decide⟩ (phBox t665p ph665).1) && decide (Q.Le (phBox t665p ph665).2 ⟨448129, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(133/2) ∈ [44.80240, 44.81290]`.** -/
theorem phase_half665 : R.Le (R.ofQ ⟨56003, 1250, by decide⟩) (phE (R.ofQ t665p)).im ∧ R.Le (phE (R.ofQ t665p)).im (R.ofQ ⟨448129, 10000, by decide⟩) := by
  have h := ph665_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
