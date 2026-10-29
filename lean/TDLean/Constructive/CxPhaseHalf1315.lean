/-
  TDLean.Constructive.CxPhaseHalf1315 -- **the certified phase `B(263/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `133.813010143255`.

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


abbrev t1315p : Q := ⟨263, 2, by decide⟩

/-- The phase datum at `t = 263/2`. -/
def ph1315 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨34585, 8, by decide⟩, dy 10120805144980553325676255, dy 10120805144980555743527895, ⟨1, 263, by decide⟩, ⟨2298326984245580233549, 604462909807314587353088, by decide⟩, 64⟩

theorem ph1315_ok : phOK t1315p ph1315 && decide (Q.Le ⟨1338103, 10000, by decide⟩ (phBox t1315p ph1315).1) && decide (Q.Le (phBox t1315p ph1315).2 ⟨1338157, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(263/2) ∈ [133.81030, 133.81570]`.** -/
theorem phase_half1315 : R.Le (R.ofQ ⟨1338103, 10000, by decide⟩) (phE (R.ofQ t1315p)).im ∧ R.Le (phE (R.ofQ t1315p)).im (R.ofQ ⟨1338157, 10000, by decide⟩) := by
  have h := ph1315_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
