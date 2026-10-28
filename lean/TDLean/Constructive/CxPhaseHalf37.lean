/-
  TDLean.Constructive.CxPhaseHalf37 -- **the certified phase `B(37)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `13.913623781372`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t37p : Q := ⟨37, 1, by decide⟩

/-- The phase datum at `t = 37`. -/
def ph37 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨5477, 16, by decide⟩, dy 7054957495355745046967539, dy 7054957495355747464819179, ⟨1, 74, by decide⟩, dy 16335841058487046979409, 17⟩

theorem ph37_ok : phOK t37p ph37 && decide (Q.Le ⟨1738, 125, by decide⟩ (phBox t37p ph37).1) && decide (Q.Le (phBox t37p ph37).2 ⟨139233, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(37) ∈ [13.90400, 13.92330]`.** -/
theorem phase_half37 : R.Le (R.ofQ ⟨1738, 125, by decide⟩) (phE (R.ofQ t37p)).im ∧ R.Le (phE (R.ofQ t37p)).im (R.ofQ ⟨139233, 10000, by decide⟩) := by
  have h := ph37_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
