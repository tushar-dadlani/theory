/-
  TDLean.Constructive.CxPhaseHalf15125 -- **the certified phase `B(605/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `164.550978514138`.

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


abbrev t15125p : Q := ⟨605, 4, by decide⟩

/-- The phase datum at `t = 605/4`. -/
def ph15125 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨366029, 64, by decide⟩, ⟨5229562098992594778104397, 604462909807314587353088, by decide⟩, ⟨5229562098992595987030217, 604462909807314587353088, by decide⟩, ⟨2, 605, by decide⟩, ⟨1998217216269361824799, 604462909807314587353088, by decide⟩, 74⟩

theorem ph15125_ok : phOK t15125p ph15125 && decide (Q.Le ⟨822743, 5000, by decide⟩ (phBox t15125p ph15125).1) && decide (Q.Le (phBox t15125p ph15125).2 ⟨822767, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(605/4) ∈ [164.54860, 164.55340]`.** -/
theorem phase_half15125 : R.Le (R.ofQ ⟨822743, 5000, by decide⟩) (phE (R.ofQ t15125p)).im ∧ R.Le (phE (R.ofQ t15125p)).im (R.ofQ ⟨822767, 5000, by decide⟩) := by
  have h := ph15125_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
