/-
  TDLean.Constructive.CxPhaseHalf1075 -- **the certified phase `B(215/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `98.488285826937`.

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


abbrev t1075p : Q := ⟨215, 2, by decide⟩

/-- The phase datum at `t = 215/2`. -/
def ph1075 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨23113, 8, by decide⟩, ⟨4816789009659003519736099, 604462909807314587353088, by decide⟩, ⟨4816789009659004728661919, 604462909807314587353088, by decide⟩, ⟨1, 215, by decide⟩, dy 5622870242030871504419, 52⟩

theorem ph1075_ok : phOK t1075p ph1075 && decide (Q.Le ⟨19697, 200, by decide⟩ (phBox t1075p ph1075).1) && decide (Q.Le (phBox t1075p ph1075).2 ⟨246229, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(215/2) ∈ [98.48500, 98.49160]`.** -/
theorem phase_half1075 : R.Le (R.ofQ ⟨19697, 200, by decide⟩) (phE (R.ofQ t1075p)).im ∧ R.Le (phE (R.ofQ t1075p)).im (R.ofQ ⟨246229, 2500, by decide⟩) := by
  have h := ph1075_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
