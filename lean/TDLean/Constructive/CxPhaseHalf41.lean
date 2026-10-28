/-
  TDLean.Constructive.CxPhaseHalf41 -- **the certified phase `B(41)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `17.563621330611`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t41p : Q := ⟨41, 1, by decide⟩

/-- The phase datum at `t = 41`. -/
def ph41 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨6725, 16, by decide⟩, dy 7303119041420945048656927, dy 7303119041420947466508567, ⟨1, 82, by decide⟩, ⟨7371133500466361402007, 604462909807314587353088, by decide⟩, 19⟩

theorem ph41_ok : phOK t41p ph41 && decide (Q.Le ⟨175549, 10000, by decide⟩ (phBox t41p ph41).1) && decide (Q.Le (phBox t41p ph41).2 ⟨175723, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(41) ∈ [17.55490, 17.57230]`.** -/
theorem phase_half41 : R.Le (R.ofQ ⟨175549, 10000, by decide⟩) (phE (R.ofQ t41p)).im ∧ R.Le (phE (R.ofQ t41p)).im (R.ofQ ⟨175723, 10000, by decide⟩) := by
  have h := ph41_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
