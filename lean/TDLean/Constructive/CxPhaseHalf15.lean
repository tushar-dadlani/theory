/-
  TDLean.Constructive.CxPhaseHalf15 -- **the certified phase `B(15)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `-1.353905968968`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t15p : Q := ⟨15, 1, by decide⟩

/-- The phase datum at `t = 15`. -/
def ph15 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨901, 16, by decide⟩, ⟨2436539538159296270887507, 604462909807314587353088, by decide⟩, ⟨2436539538159297479813327, 604462909807314587353088, by decide⟩, ⟨1, 30, by decide⟩, dy 40282612252485673303485, 6⟩

theorem ph15_ok : phOK t15p ph15 && decide (Q.Le ⟨-3449, 2500, by decide⟩ (phBox t15p ph15).1) && decide (Q.Le (phBox t15p ph15).2 ⟨-6641, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(15) ∈ [-1.37960, -1.32820]`.** -/
theorem phase_half15 : R.Le (R.ofQ ⟨-3449, 2500, by decide⟩) (phE (R.ofQ t15p)).im ∧ R.Le (phE (R.ofQ t15p)).im (R.ofQ ⟨-6641, 5000, by decide⟩) := by
  have h := ph15_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
