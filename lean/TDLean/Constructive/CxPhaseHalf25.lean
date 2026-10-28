/-
  TDLean.Constructive.CxPhaseHalf25 -- **the certified phase `B(25)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `4.377284232664`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t25p : Q := ⟨25, 1, by decide⟩

/-- The phase datum at `t = 25`. -/
def ph25 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨2501, 16, by decide⟩, dy 6107320616528569572779361, dy 6107320616528571990631001, ⟨1, 50, by decide⟩, ⟨12087646681799238533499, 604462909807314587353088, by decide⟩, 11⟩

theorem ph25_ok : phOK t25p ph25 && decide (Q.Le ⟨43627, 10000, by decide⟩ (phBox t25p ph25).1) && decide (Q.Le (phBox t25p ph25).2 ⟨43919, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(25) ∈ [4.36270, 4.39190]`.** -/
theorem phase_half25 : R.Le (R.ofQ ⟨43627, 10000, by decide⟩) (phE (R.ofQ t25p)).im ∧ R.Le (phE (R.ofQ t25p)).im (R.ofQ ⟨43919, 10000, by decide⟩) := by
  have h := ph25_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
