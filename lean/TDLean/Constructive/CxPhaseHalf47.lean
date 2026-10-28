/-
  TDLean.Constructive.CxPhaseHalf47 -- **the certified phase `B(47)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `23.399647684003`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t47p : Q := ⟨47, 1, by decide⟩

/-- The phase datum at `t = 47`. -/
def ph47 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨8837, 16, by decide⟩, ⟨3816647726903443518721795, 604462909807314587353088, by decide⟩, dy 7633295453806889455295231, ⟨1, 94, by decide⟩, ⟨3215106959140523808251, 302231454903657293676544, by decide⟩, 22⟩

theorem ph47_ok : phOK t47p ph47 && decide (Q.Le ⟨233921, 10000, by decide⟩ (phBox t47p ph47).1) && decide (Q.Le (phBox t47p ph47).2 ⟨29259, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(47) ∈ [23.39210, 23.40720]`.** -/
theorem phase_half47 : R.Le (R.ofQ ⟨233921, 10000, by decide⟩) (phE (R.ofQ t47p)).im ∧ R.Le (phE (R.ofQ t47p)).im (R.ofQ ⟨29259, 1250, by decide⟩) := by
  have h := ph47_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
