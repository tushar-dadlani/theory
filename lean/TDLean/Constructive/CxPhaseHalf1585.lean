/-
  TDLean.Constructive.CxPhaseHalf1585 -- **the certified phase `B(317/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `176.167777886481`.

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


abbrev t1585p : Q := ⟨317, 2, by decide⟩

/-- The phase datum at `t = 317/2`. -/
def ph1585 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨50245, 8, by decide⟩, dy 10572328031010997819483311, ⟨1321541003876375029666869, 151115727451828646838272, by decide⟩, ⟨1, 317, by decide⟩, ⟨238352091777492240855, 75557863725914323419136, by decide⟩, 78⟩

theorem ph1585_ok : phOK t1585p ph1585 && decide (Q.Le ⟨352331, 2000, by decide⟩ (phBox t1585p ph1585).1) && decide (Q.Le (phBox t1585p ph1585).2 ⟨1761701, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(317/2) ∈ [176.16550, 176.17010]`.** -/
theorem phase_half1585 : R.Le (R.ofQ ⟨352331, 2000, by decide⟩) (phE (R.ofQ t1585p)).im ∧ R.Le (phE (R.ofQ t1585p)).im (R.ofQ ⟨1761701, 10000, by decide⟩) := by
  have h := ph1585_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
