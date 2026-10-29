/-
  TDLean.Constructive.CxPhaseHalf1765 -- **the certified phase `B(353/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `205.711279467256`.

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


abbrev t1765p : Q := ⟨353, 2, by decide⟩

/-- The phase datum at `t = 353/2`. -/
def ph1765 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨62305, 8, by decide⟩, ⟨5416202508084480623386783, 604462909807314587353088, by decide⟩, ⟨5416202508084481832312603, 604462909807314587353088, by decide⟩, ⟨1, 353, by decide⟩, dy 3424709874539149656967, 87⟩

theorem ph1765_ok : phOK t1765p ph1765 && decide (Q.Le ⟨514273, 2500, by decide⟩ (phBox t1765p ph1765).1) && decide (Q.Le (phBox t1765p ph1765).2 ⟨2057133, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(353/2) ∈ [205.70920, 205.71330]`.** -/
theorem phase_half1765 : R.Le (R.ofQ ⟨514273, 2500, by decide⟩) (phE (R.ofQ t1765p)).im ∧ R.Le (phE (R.ofQ t1765p)).im (R.ofQ ⟨2057133, 10000, by decide⟩) := by
  have h := ph1765_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
