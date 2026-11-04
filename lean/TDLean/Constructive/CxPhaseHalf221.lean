/-
  TDLean.Constructive.CxPhaseHalf221 -- **the certified phase `B(221)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `282.519712012381`.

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


abbrev t221p : Q := ⟨221, 1, by decide⟩

/-- The phase datum at `t = 221`. -/
def ph221 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨195365, 16, by decide⟩, ⟨5688017838999812953078673, 604462909807314587353088, by decide⟩, ⟨5688017838999814162004493, 604462909807314587353088, by decide⟩, ⟨1, 442, by decide⟩, dy 2735121622016867022737, 109⟩

theorem ph221_ok : phOK t221p ph221 && decide (Q.Le ⟨141259, 500, by decide⟩ (phBox t221p ph221).1) && decide (Q.Le (phBox t221p ph221).2 ⟨1412607, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(221) ∈ [282.51800, 282.52140]`.** -/
theorem phase_half221 : R.Le (R.ofQ ⟨141259, 500, by decide⟩) (phE (R.ofQ t221p)).im ∧ R.Le (phE (R.ofQ t221p)).im (R.ofQ ⟨1412607, 5000, by decide⟩) := by
  have h := ph221_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
