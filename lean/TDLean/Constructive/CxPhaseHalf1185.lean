/-
  TDLean.Constructive.CxPhaseHalf1185 -- **the certified phase `B(237/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `114.378259915153`.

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


abbrev t1185p : Q := ⟨237, 2, by decide⟩

/-- The phase datum at `t = 237/2`. -/
def ph1185 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨28085, 8, by decide⟩, ⟨4934562802487926650774387, 604462909807314587353088, by decide⟩, ⟨4934562802487927859700207, 604462909807314587353088, by decide⟩, ⟨1, 237, by decide⟩, dy 5100922554242042759175, 58⟩

theorem ph1185_ok : phOK t1185p ph1185 && decide (Q.Le ⟨1143753, 10000, by decide⟩ (phBox t1185p ph1185).1) && decide (Q.Le (phBox t1185p ph1185).2 ⟨1143813, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(237/2) ∈ [114.37530, 114.38130]`.** -/
theorem phase_half1185 : R.Le (R.ofQ ⟨1143753, 10000, by decide⟩) (phE (R.ofQ t1185p)).im ∧ R.Le (phE (R.ofQ t1185p)).im (R.ofQ ⟨1143813, 10000, by decide⟩) := by
  have h := ph1185_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
