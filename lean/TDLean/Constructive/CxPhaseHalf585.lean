/-
  TDLean.Constructive.CxPhaseHalf585 -- **the certified phase `B(117/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `35.621634324439`.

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


abbrev t585p : Q := ⟨117, 2, by decide⟩

/-- The phase datum at `t = 117/2`. -/
def ph585 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨6845, 8, by decide⟩, dy 8162464271501377619082663, dy 8162464271501380036934303, ⟨1, 117, by decide⟩, ⟨2583111929519376120119, 302231454903657293676544, by decide⟩, 28⟩

theorem ph585_ok : phOK t585p ph585 && decide (Q.Le ⟨89039, 2500, by decide⟩ (phBox t585p ph585).1) && decide (Q.Le (phBox t585p ph585).2 ⟨89069, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(117/2) ∈ [35.61560, 35.62760]`.** -/
theorem phase_half585 : R.Le (R.ofQ ⟨89039, 2500, by decide⟩) (phE (R.ofQ t585p)).im ∧ R.Le (phE (R.ofQ t585p)).im (R.ofQ ⟨89069, 2500, by decide⟩) := by
  have h := ph585_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
