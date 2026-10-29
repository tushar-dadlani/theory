/-
  TDLean.Constructive.CxPhaseHalf785 -- **the certified phase `B(157/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `59.474635582026`.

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


abbrev t785p : Q := ⟨157, 2, by decide⟩

/-- The phase datum at `t = 157/2`. -/
def ph785 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨12325, 8, by decide⟩, dy 8873447159958086732111055, ⟨1109180894994761143745337, 151115727451828646838272, by decide⟩, ⟨1, 157, by decide⟩, dy 7700060327822147047471, 38⟩

theorem ph785_ok : phOK t785p ph785 && decide (Q.Le ⟨297351, 5000, by decide⟩ (phBox t785p ph785).1) && decide (Q.Le (phBox t785p ph785).2 ⟨594791, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(157/2) ∈ [59.47020, 59.47910]`.** -/
theorem phase_half785 : R.Le (R.ofQ ⟨297351, 5000, by decide⟩) (phE (R.ofQ t785p)).im ∧ R.Le (phE (R.ofQ t785p)).im (R.ofQ ⟨594791, 10000, by decide⟩) := by
  have h := ph785_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
