/-
  TDLean.Constructive.CxPhaseHalf22 -- **the certified phase `B(22)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `2.400641190588`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t22p : Q := ⟨22, 1, by decide⟩

/-- The phase datum at `t = 22`. -/
def ph22 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨1937, 16, by decide⟩, ⟨2899189649986954370909451, 604462909807314587353088, by decide⟩, dy 5798379299973911159670543, ⟨1, 44, by decide⟩, ⟨6867714407469973672561, 302231454903657293676544, by decide⟩, 10⟩

theorem ph22_ok : phOK t22p ph22 && decide (Q.Le ⟨23847, 10000, by decide⟩ (phBox t22p ph22).1) && decide (Q.Le (phBox t22p ph22).2 ⟨12083, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(22) ∈ [2.38470, 2.41660]`.** -/
theorem phase_half22 : R.Le (R.ofQ ⟨23847, 10000, by decide⟩) (phE (R.ofQ t22p)).im ∧ R.Le (phE (R.ofQ t22p)).im (R.ofQ ⟨12083, 5000, by decide⟩) := by
  have h := ph22_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
