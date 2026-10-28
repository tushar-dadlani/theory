/-
  TDLean.Constructive.CxPhaseHalf31 -- **the certified phase `B(31)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `8.853055833771`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx



/-- The phase datum at `t = 31`. -/
abbrev t31p : Q := ⟨31, 1, by decide⟩

def ph31 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨3845, 16, by decide⟩, ⟨3313629500321813923007921, 604462909807314587353088, by decide⟩, dy 6627259000643630263867483, ⟨1, 62, by decide⟩, ⟨4874278240715642354797, 302231454903657293676544, by decide⟩, 14⟩

theorem ph31_ok : phOK t31p ph31 && decide (Q.Le ⟨17683, 2000, by decide⟩ (phBox t31p ph31).1) && decide (Q.Le (phBox t31p ph31).2 ⟨88647, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(31) ∈ [8.84150, 8.86470]`.** -/
theorem phase_half31 : R.Le (R.ofQ ⟨17683, 2000, by decide⟩) (phE (R.ofQ t31p)).im ∧ R.Le (phE (R.ofQ t31p)).im (R.ofQ ⟨88647, 10000, by decide⟩) := by
  have h := ph31_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
