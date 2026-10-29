/-
  TDLean.Constructive.CxPhaseHalf1785 -- **the certified phase `B(357/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `209.052355817088`.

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


abbrev t1785p : Q := ⟨357, 2, by decide⟩

/-- The phase datum at `t = 357/2`. -/
def ph1785 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨63725, 8, by decide⟩, ⟨5429824243486253949172277, 604462909807314587353088, by decide⟩, ⟨5429824243486255158098097, 604462909807314587353088, by decide⟩, ⟨1, 357, by decide⟩, dy 3386337976959087501657, 88⟩

theorem ph1785_ok : phOK t1785p ph1785 && decide (Q.Le ⟨2090503, 10000, by decide⟩ (phBox t1785p ph1785).1) && decide (Q.Le (phBox t1785p ph1785).2 ⟨130659, 625, by decide⟩) = true := by
  decide +kernel

/-- **`B(357/2) ∈ [209.05030, 209.05440]`.** -/
theorem phase_half1785 : R.Le (R.ofQ ⟨2090503, 10000, by decide⟩) (phE (R.ofQ t1785p)).im ∧ R.Le (phE (R.ofQ t1785p)).im (R.ofQ ⟨130659, 625, by decide⟩) := by
  have h := ph1785_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
