/-
  TDLean.Constructive.CxPhaseHalf11125 -- **the certified phase `B(445/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `103.844832587504`.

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


abbrev t11125p : Q := ⟨445, 4, by decide⟩

/-- The phase datum at `t = 445/4`. -/
def ph11125 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨198029, 64, by decide⟩, dy 9716482178459329507094005, dy 9716482178459331924945645, ⟨2, 445, by decide⟩, ⟨2716668943430188497785, 604462909807314587353088, by decide⟩, 54⟩

theorem ph11125_ok : phOK t11125p ph11125 && decide (Q.Le ⟨64901, 625, by decide⟩ (phBox t11125p ph11125).1) && decide (Q.Le (phBox t11125p ph11125).2 ⟨12981, 125, by decide⟩) = true := by
  decide +kernel

/-- **`B(445/4) ∈ [103.84160, 103.84800]`.** -/
theorem phase_half11125 : R.Le (R.ofQ ⟨64901, 625, by decide⟩) (phE (R.ofQ t11125p)).im ∧ R.Le (phE (R.ofQ t11125p)).im (R.ofQ ⟨12981, 125, by decide⟩) := by
  have h := ph11125_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
