/-
  TDLean.Constructive.CxPhaseHalf87 -- **the certified phase `B(87)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `70.428806835701`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx

-- Synchronous elaboration: with `Elab.async` each `decide +kernel` theorem is slower by ~0.3 s per
-- preceding theorem in the file (quadratic); see W575.
set_option Elab.async false
set_option linter.style.longLine false


abbrev t87p : Q := ⟨87, 1, by decide⟩

/-- The phase datum at `t = 87`. -/
def ph87 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨30277, 16, by decide⟩, ⟨1140252018512821495117543, 151115727451828646838272, by decide⟩, dy 9122016148102574378791985, ⟨1, 174, by decide⟩, ⟨3473886522476468744571, 604462909807314587353088, by decide⟩, 42⟩

theorem ph87_ok : phOK t87p ph87 && decide (Q.Le ⟨704247, 10000, by decide⟩ (phBox t87p ph87).1) && decide (Q.Le (phBox t87p ph87).2 ⟨704329, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(87) ∈ [70.42470, 70.43290]`.** -/
theorem phase_half87 : R.Le (R.ofQ ⟨704247, 10000, by decide⟩) (phE (R.ofQ t87p)).im ∧ R.Le (phE (R.ofQ t87p)).im (R.ofQ ⟨704329, 10000, by decide⟩) := by
  have h := ph87_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
