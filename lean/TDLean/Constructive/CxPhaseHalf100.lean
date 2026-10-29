/-
  TDLean.Constructive.CxPhaseHalf100 -- **the certified phase `B(100)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `87.973831879010`.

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


abbrev t100p : Q := ⟨100, 1, by decide⟩

/-- The phase datum at `t = 100`. -/
def ph100 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨40001, 16, by decide⟩, dy 9458721459144718916194905, dy 9458721459144721334046545, ⟨1, 200, by decide⟩, dy 6044578726919560409027, 49⟩

theorem ph100_ok : phOK t100p ph100 && decide (Q.Le ⟨879703, 10000, by decide⟩ (phBox t100p ph100).1) && decide (Q.Le (phBox t100p ph100).2 ⟨879773, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(100) ∈ [87.97030, 87.97730]`.** -/
theorem phase_half100 : R.Le (R.ofQ ⟨879703, 10000, by decide⟩) (phE (R.ofQ t100p)).im ∧ R.Le (phE (R.ofQ t100p)).im (R.ofQ ⟨879773, 10000, by decide⟩) := by
  have h := ph100_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
