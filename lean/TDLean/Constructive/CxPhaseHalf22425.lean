/-
  TDLean.Constructive.CxPhaseHalf22425 -- **the certified phase `B(897/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `288.317054258713`.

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


abbrev t22425p : Q := ⟨897, 4, by decide⟩

/-- The phase datum at `t = 897/4`. -/
def ph22425 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨804613, 64, by decide⟩, ⟨5705666615523586812963311, 604462909807314587353088, by decide⟩, ⟨5705666615523588021889131, 604462909807314587353088, by decide⟩, ⟨2, 897, by decide⟩, dy 2695482310559532849627, 111⟩

theorem ph22425_ok : phOK t22425p ph22425 && decide (Q.Le ⟨1441577, 5000, by decide⟩ (phBox t22425p ph22425).1) && decide (Q.Le (phBox t22425p ph22425).2 ⟨2883187, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(897/4) ∈ [288.31540, 288.31870]`.** -/
theorem phase_half22425 : R.Le (R.ofQ ⟨1441577, 5000, by decide⟩) (phE (R.ofQ t22425p)).im ∧ R.Le (phE (R.ofQ t22425p)).im (R.ofQ ⟨2883187, 10000, by decide⟩) := by
  have h := ph22425_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
