/-
  TDLean.Constructive.CxPhaseHalf19775 -- **the certified phase `B(791/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `241.765635748895`.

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


abbrev t19775p : Q := ⟨791, 4, by decide⟩

/-- The phase datum at `t = 791/4`. -/
def ph19775 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨625685, 64, by decide⟩, dy 11107271018879636482073557, dy 11107271018879638899925197, ⟨2, 791, by decide⟩, ⟨1528347968887266628283, 604462909807314587353088, by decide⟩, 97⟩

theorem ph19775_ok : phOK t19775p ph19775 && decide (Q.Le ⟨1208819, 5000, by decide⟩ (phBox t19775p ph19775).1) && decide (Q.Le (phBox t19775p ph19775).2 ⟨96707, 400, by decide⟩) = true := by
  decide +kernel

/-- **`B(791/4) ∈ [241.76380, 241.76750]`.** -/
theorem phase_half19775 : R.Le (R.ofQ ⟨1208819, 5000, by decide⟩) (phE (R.ofQ t19775p)).im ∧ R.Le (phE (R.ofQ t19775p)).im (R.ofQ ⟨96707, 400, by decide⟩) := by
  have h := ph19775_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
