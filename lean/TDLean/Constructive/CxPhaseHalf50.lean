/-
  TDLean.Constructive.CxPhaseHalf50 -- **the certified phase `B(50)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `26.464699247947`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx


abbrev t50p : Q := ⟨50, 1, by decide⟩

/-- The phase datum at `t = 50`. -/
def ph50 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨10001, 16, by decide⟩, ⟨1945721269042686099995377, 302231454903657293676544, by decide⟩, ⟨1945721269042686704458287, 302231454903657293676544, by decide⟩, ⟨1, 100, by decide⟩, dy 12088855245049876360391, 24⟩

theorem ph50_ok : phOK t50p ph50 && decide (Q.Le ⟨264577, 10000, by decide⟩ (phBox t50p ph50).1) && decide (Q.Le (phBox t50p ph50).2 ⟨66179, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(50) ∈ [26.45770, 26.47160]`.** -/
theorem phase_half50 : R.Le (R.ofQ ⟨264577, 10000, by decide⟩) (phE (R.ofQ t50p)).im ∧ R.Le (phE (R.ofQ t50p)).im (R.ofQ ⟨66179, 2500, by decide⟩) := by
  have h := ph50_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
