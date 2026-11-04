/-
  TDLean.Constructive.CxPhaseHalf21475 -- **the certified phase `B(859/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `271.438454991834`.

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


abbrev t21475p : Q := ⟨859, 4, by decide⟩

/-- The phase datum at `t = 859/4`. -/
def ph21475 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨737885, 64, by decide⟩, ⟨5653336187762068123108751, 604462909807314587353088, by decide⟩, ⟨5653336187762069332034571, 604462909807314587353088, by decide⟩, ⟨2, 859, by decide⟩, ⟨351840406030753455761, 151115727451828646838272, by decide⟩, 106⟩

theorem ph21475_ok : phOK t21475p ph21475 && decide (Q.Le ⟨2714367, 10000, by decide⟩ (phBox t21475p ph21475).1) && decide (Q.Le (phBox t21475p ph21475).2 ⟨1357201, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(859/4) ∈ [271.43670, 271.44020]`.** -/
theorem phase_half21475 : R.Le (R.ofQ ⟨2714367, 10000, by decide⟩) (phE (R.ofQ t21475p)).im ∧ R.Le (phE (R.ofQ t21475p)).im (R.ofQ ⟨1357201, 5000, by decide⟩) := by
  have h := ph21475_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
