/-
  TDLean.Constructive.CxPhaseHalf1435 -- **the certified phase `B(287/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `152.325466793048`.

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


abbrev t1435p : Q := ⟨287, 2, by decide⟩

/-- The phase datum at `t = 287/2`. -/
def ph1435 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨41185, 8, by decide⟩, dy 10331948935937655282667537, ⟨5165974467968828850259589, 604462909807314587353088, by decide⟩, ⟨1, 287, by decide⟩, dy 4212268039488129475989, 70⟩

theorem ph1435_ok : phOK t1435p ph1435 && decide (Q.Le ⟨152323, 1000, by decide⟩ (phBox t1435p ph1435).1) && decide (Q.Le (phBox t1435p ph1435).2 ⟨19041, 125, by decide⟩) = true := by
  decide +kernel

/-- **`B(287/2) ∈ [152.32300, 152.32800]`.** -/
theorem phase_half1435 : R.Le (R.ofQ ⟨152323, 1000, by decide⟩) (phE (R.ofQ t1435p)).im ∧ R.Le (phE (R.ofQ t1435p)).im (R.ofQ ⟨19041, 125, by decide⟩) := by
  have h := ph1435_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
