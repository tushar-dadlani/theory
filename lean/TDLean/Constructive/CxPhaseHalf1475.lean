/-
  TDLean.Constructive.CxPhaseHalf1475 -- **the certified phase `B(295/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `158.609966415138`.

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


abbrev t1475p : Q := ⟨295, 2, by decide⟩

/-- The phase datum at `t = 295/2`. -/
def ph1475 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨43513, 8, by decide⟩, dy 10398422485722015106778519, dy 10398422485722017524630159, ⟨1, 295, by decide⟩, dy 4098037929076223671931, 72⟩

theorem ph1475_ok : phOK t1475p ph1475 && decide (Q.Le ⟨63443, 400, by decide⟩ (phBox t1475p ph1475).1) && decide (Q.Le (phBox t1475p ph1475).2 ⟨396531, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(295/2) ∈ [158.60750, 158.61240]`.** -/
theorem phase_half1475 : R.Le (R.ofQ ⟨63443, 400, by decide⟩) (phE (R.ofQ t1475p)).im ∧ R.Le (phE (R.ofQ t1475p)).im (R.ofQ ⟨396531, 2500, by decide⟩) := by
  have h := ph1475_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
