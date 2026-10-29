/-
  TDLean.Constructive.CxPhaseHalf147 -- **the certified phase `B(147)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `157.821407169917`.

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


abbrev t147p : Q := ⟨147, 1, by decide⟩

/-- The phase datum at `t = 147`. -/
def ph147 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨86437, 16, by decide⟩, dy 10390212549950499032724439, dy 10390212549950501450576079, ⟨1, 294, by decide⟩, ⟨2055988363135851157445, 604462909807314587353088, by decide⟩, 72⟩

theorem ph147_ok : phOK t147p ph147 && decide (Q.Le ⟨157819, 1000, by decide⟩ (phBox t147p ph147).1) && decide (Q.Le (phBox t147p ph147).2 ⟨1578239, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(147) ∈ [157.81900, 157.82390]`.** -/
theorem phase_half147 : R.Le (R.ofQ ⟨157819, 1000, by decide⟩) (phE (R.ofQ t147p)).im ∧ R.Le (phE (R.ofQ t147p)).im (R.ofQ ⟨1578239, 10000, by decide⟩) := by
  have h := ph147_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
