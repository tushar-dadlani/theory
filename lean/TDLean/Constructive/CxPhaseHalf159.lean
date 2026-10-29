/-
  TDLean.Constructive.CxPhaseHalf159 -- **the certified phase `B(159)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `176.975137456015`.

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


abbrev t159p : Q := ⟨159, 1, by decide⟩

/-- The phase datum at `t = 159`. -/
def ph159 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨101125, 16, by decide⟩, ⟨5289971621258217524498909, 604462909807314587353088, by decide⟩, ⟨5289971621258218733424729, 604462909807314587353088, by decide⟩, ⟨1, 318, by decide⟩, dy 3801640989548777276595, 78⟩

theorem ph159_ok : phOK t159p ph159 && decide (Q.Le ⟨1769729, 10000, by decide⟩ (phBox t159p ph159).1) && decide (Q.Le (phBox t159p ph159).2 ⟨884887, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(159) ∈ [176.97290, 176.97740]`.** -/
theorem phase_half159 : R.Le (R.ofQ ⟨1769729, 10000, by decide⟩) (phE (R.ofQ t159p)).im ∧ R.Le (phE (R.ofQ t159p)).im (R.ofQ ⟨884887, 5000, by decide⟩) := by
  have h := ph159_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
