/-
  TDLean.Constructive.CxPhaseHalf21625 -- **the certified phase `B(865/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `274.089760303933`.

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


abbrev t21625p : Q := ⟨865, 4, by decide⟩

/-- The phase datum at `t = 865/4`. -/
def ph21625 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨748229, 64, by decide⟩, ⟨5661750973324967823588185, 604462909807314587353088, by decide⟩, ⟨5661750973324969032514005, 604462909807314587353088, by decide⟩, ⟨2, 865, by decide⟩, dy 2795199226177045659055, 107⟩

theorem ph21625_ok : phOK t21625p ph21625 && decide (Q.Le ⟨2740881, 10000, by decide⟩ (phBox t21625p ph21625).1) && decide (Q.Le (phBox t21625p ph21625).2 ⟨548183, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(865/4) ∈ [274.08810, 274.09150]`.** -/
theorem phase_half21625 : R.Le (R.ofQ ⟨2740881, 10000, by decide⟩) (phE (R.ofQ t21625p)).im ∧ R.Le (phE (R.ofQ t21625p)).im (R.ofQ ⟨548183, 2000, by decide⟩) := by
  have h := ph21625_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
