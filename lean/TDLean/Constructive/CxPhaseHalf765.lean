/-
  TDLean.Constructive.CxPhaseHalf765 -- **the certified phase `B(153/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `56.962324904662`.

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


abbrev t765p : Q := ⟨153, 2, by decide⟩

/-- The phase datum at `t = 153/2`. -/
def ph765 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨11705, 8, by decide⟩, ⟨4405525061661152455314631, 604462909807314587353088, by decide⟩, dy 8811050123322307328480903, ⟨1, 153, by decide⟩, ⟨987670429339298758865, 151115727451828646838272, by decide⟩, 37⟩

theorem ph765_ok : phOK t765p ph765 && decide (Q.Le ⟨569577, 10000, by decide⟩ (phBox t765p ph765).1) && decide (Q.Le (phBox t765p ph765).2 ⟨569669, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(153/2) ∈ [56.95770, 56.96690]`.** -/
theorem phase_half765 : R.Le (R.ofQ ⟨569577, 10000, by decide⟩) (phE (R.ofQ t765p)).im ∧ R.Le (phE (R.ofQ t765p)).im (R.ofQ ⟨569669, 10000, by decide⟩) := by
  have h := ph765_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
