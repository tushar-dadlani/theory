/-
  TDLean.Constructive.CxPhaseHalf38 -- **the certified phase `B(38)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `14.806707569675`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t38p : Q := ⟨38, 1, by decide⟩

/-- The phase datum at `t = 38`. -/
def ph38 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨5777, 16, by decide⟩, ⟨3559712947916774763127991, 604462909807314587353088, by decide⟩, ⟨3559712947916775972053811, 604462909807314587353088, by decide⟩, ⟨1, 76, by decide⟩, ⟨7953000392590972645187, 604462909807314587353088, by decide⟩, 18⟩

theorem ph38_ok : phOK t38p ph38 && decide (Q.Le ⟨18497, 1250, by decide⟩ (phBox t38p ph38).1) && decide (Q.Le (phBox t38p ph38).2 ⟨148159, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(38) ∈ [14.79760, 14.81590]`.** -/
theorem phase_half38 : R.Le (R.ofQ ⟨18497, 1250, by decide⟩) (phE (R.ofQ t38p)).im ∧ R.Le (phE (R.ofQ t38p)).im (R.ofQ ⟨148159, 10000, by decide⟩) := by
  have h := ph38_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
