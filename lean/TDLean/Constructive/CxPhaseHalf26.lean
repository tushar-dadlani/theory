/-
  TDLean.Constructive.CxPhaseHalf26 -- **the certified phase `B(26)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `5.077364550799`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t26p : Q := ⟨26, 1, by decide⟩

/-- The phase datum at `t = 26`. -/
def ph26 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨2705, 16, by decide⟩, ⟨3101057006889118773358567, 604462909807314587353088, by decide⟩, ⟨3101057006889119982284387, 604462909807314587353088, by decide⟩, ⟨1, 52, by decide⟩, dy 23245708141490732806397, 12⟩

theorem ph26_ok : phOK t26p ph26 && decide (Q.Le ⟨50639, 10000, by decide⟩ (phBox t26p ph26).1) && decide (Q.Le (phBox t26p ph26).2 ⟨12727, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(26) ∈ [5.06390, 5.09080]`.** -/
theorem phase_half26 : R.Le (R.ofQ ⟨50639, 10000, by decide⟩) (phE (R.ofQ t26p)).im ∧ R.Le (phE (R.ofQ t26p)).im (R.ofQ ⟨12727, 2500, by decide⟩) := by
  have h := ph26_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
