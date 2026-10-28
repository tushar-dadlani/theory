/-
  TDLean.Constructive.CxPhaseHalf14 -- **the certified phase `B(14)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `-1.771051020075`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t14p : Q := ⟨14, 1, by decide⟩

/-- The phase datum at `t = 14`. -/
def ph14 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨785, 16, by decide⟩, ⟨2353231529161990242793061, 604462909807314587353088, by decide⟩, ⟨2353231529161991451718881, 604462909807314587353088, by decide⟩, ⟨1, 28, by decide⟩, ⟨21578789527683365110481, 604462909807314587353088, by decide⟩, 6⟩

theorem ph14_ok : phOK t14p ph14 && decide (Q.Le ⟨-17967, 10000, by decide⟩ (phBox t14p ph14).1) && decide (Q.Le (phBox t14p ph14).2 ⟨-8727, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(14) ∈ [-1.79670, -1.74540]`.** -/
theorem phase_half14 : R.Le (R.ofQ ⟨-17967, 10000, by decide⟩) (phE (R.ofQ t14p)).im ∧ R.Le (phE (R.ofQ t14p)).im (R.ofQ ⟨-8727, 5000, by decide⟩) := by
  have h := ph14_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
