/-
  TDLean.Constructive.CxPhaseHalf49 -- **the certified phase `B(49)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `25.432736470660`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t49p : Q := ⟨49, 1, by decide⟩

/-- The phase datum at `t = 49`. -/
def ph49 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨9605, 16, by decide⟩, dy 7734042911399542107638891, dy 7734042911399544525490531, ⟨1, 98, by decide⟩, dy 12335549623752949741513, 23⟩

theorem ph49_ok : phOK t49p ph49 && decide (Q.Le ⟨50851, 2000, by decide⟩ (phBox t49p ph49).1) && decide (Q.Le (phBox t49p ph49).2 ⟨636, 25, by decide⟩) = true := by
  decide +kernel

/-- **`B(49) ∈ [25.42550, 25.44000]`.** -/
theorem phase_half49 : R.Le (R.ofQ ⟨50851, 2000, by decide⟩) (phE (R.ofQ t49p)).im ∧ R.Le (phE (R.ofQ t49p)).im (R.ofQ ⟨636, 25, by decide⟩) := by
  have h := ph49_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
