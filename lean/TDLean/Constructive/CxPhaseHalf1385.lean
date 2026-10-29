/-
  TDLean.Constructive.CxPhaseHalf1385 -- **the certified phase `B(277/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `144.548437902903`.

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


abbrev t1385p : Q := ⟨277, 2, by decide⟩

/-- The phase datum at `t = 277/2`. -/
def ph1385 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨38365, 8, by decide⟩, dy 10246201608585931931970293, dy 10246201608585934349821933, ⟨1, 277, by decide⟩, dy 4364334179518153427723, 68⟩

theorem ph1385_ok : phOK t1385p ph1385 && decide (Q.Le ⟨1445459, 10000, by decide⟩ (phBox t1385p ph1385).1) && decide (Q.Le (phBox t1385p ph1385).2 ⟨144551, 1000, by decide⟩) = true := by
  decide +kernel

/-- **`B(277/2) ∈ [144.54590, 144.55100]`.** -/
theorem phase_half1385 : R.Le (R.ofQ ⟨1445459, 10000, by decide⟩) (phE (R.ofQ t1385p)).im ∧ R.Le (phE (R.ofQ t1385p)).im (R.ofQ ⟨144551, 1000, by decide⟩) := by
  have h := ph1385_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
