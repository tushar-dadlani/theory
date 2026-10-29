/-
  TDLean.Constructive.CxPhaseHalf1675 -- **the certified phase `B(335/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `190.818571674079`.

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


abbrev t1675p : Q := ⟨335, 2, by decide⟩

/-- The phase datum at `t = 335/2`. -/
def ph1675 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨56113, 8, by decide⟩, dy 10705861715869787561080591, dy 10705861715869789978932231, ⟨1, 335, by decide⟩, dy 3608723071205780191757, 82⟩

theorem ph1675_ok : phOK t1675p ph1675 && decide (Q.Le ⟨477041, 2500, by decide⟩ (phBox t1675p ph1675).1) && decide (Q.Le (phBox t1675p ph1675).2 ⟨1908207, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(335/2) ∈ [190.81640, 190.82070]`.** -/
theorem phase_half1675 : R.Le (R.ofQ ⟨477041, 2500, by decide⟩) (phE (R.ofQ t1675p)).im ∧ R.Le (phE (R.ofQ t1675p)).im (R.ofQ ⟨1908207, 10000, by decide⟩) := by
  have h := ph1675_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
