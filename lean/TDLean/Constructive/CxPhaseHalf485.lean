/-
  TDLean.Constructive.CxPhaseHalf485 -- **the certified phase `B(97/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `24.920569977608`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t485p : Q := ⟨97, 2, by decide⟩

/-- The phase datum at `t = 97/2`. -/
def ph485 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨4705, 8, by decide⟩, ⟨3854623412085132524225509, 604462909807314587353088, by decide⟩, dy 7709246824170267466302659, ⟨1, 97, by decide⟩, dy 12462711274658188208525, 23⟩

theorem ph485_ok : phOK t485p ph485 && decide (Q.Le ⟨249133, 10000, by decide⟩ (phBox t485p ph485).1) && decide (Q.Le (phBox t485p ph485).2 ⟨124639, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(97/2) ∈ [24.91330, 24.92780]`.** -/
theorem phase_half485 : R.Le (R.ofQ ⟨249133, 10000, by decide⟩) (phE (R.ofQ t485p)).im ∧ R.Le (phE (R.ofQ t485p)).im (R.ofQ ⟨124639, 5000, by decide⟩) := by
  have h := ph485_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
