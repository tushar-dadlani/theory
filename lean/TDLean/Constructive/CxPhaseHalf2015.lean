/-
  TDLean.Constructive.CxPhaseHalf2015 -- **the certified phase `B(403/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `248.250397171137`.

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


abbrev t2015p : Q := ⟨403, 2, by decide⟩

/-- The phase datum at `t = 403/2`. -/
def ph2015 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨81205, 8, by decide⟩, dy 11152691950136180162281075, dy 11152691950136182580132715, ⟨1, 403, by decide⟩, ⟨46872027697986497703, 18889465931478580854784, by decide⟩, 99⟩

theorem ph2015_ok : phOK t2015p ph2015 && decide (Q.Le ⟨1241243, 5000, by decide⟩ (phBox t2015p ph2015).1) && decide (Q.Le (phBox t2015p ph2015).2 ⟨1241261, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(403/2) ∈ [248.24860, 248.25220]`.** -/
theorem phase_half2015 : R.Le (R.ofQ ⟨1241243, 5000, by decide⟩) (phE (R.ofQ t2015p)).im ∧ R.Le (phE (R.ofQ t2015p)).im (R.ofQ ⟨1241261, 5000, by decide⟩) := by
  have h := ph2015_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
