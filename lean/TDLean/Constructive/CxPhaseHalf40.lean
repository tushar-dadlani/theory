/-
  TDLean.Constructive.CxPhaseHalf40 -- **the certified phase `B(40)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `16.632035887590`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t40p : Q := ⟨40, 1, by decide⟩

/-- The phase datum at `t = 40`. -/
def ph40 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨6401, 16, by decide⟩, ⟨905428133525995685156415, 151115727451828646838272, by decide⟩, ⟨452714066762997993693935, 75557863725914323419136, by decide⟩, ⟨1, 80, by decide⟩, ⟨7555392878940564275765, 604462909807314587353088, by decide⟩, 19⟩

theorem ph40_ok : phOK t40p ph40 && decide (Q.Le ⟨166233, 10000, by decide⟩ (phBox t40p ph40).1) && decide (Q.Le (phBox t40p ph40).2 ⟨166407, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(40) ∈ [16.62330, 16.64070]`.** -/
theorem phase_half40 : R.Le (R.ofQ ⟨166233, 10000, by decide⟩) (phE (R.ofQ t40p)).im ∧ R.Le (phE (R.ofQ t40p)).im (R.ofQ ⟨166407, 10000, by decide⟩) := by
  have h := ph40_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
