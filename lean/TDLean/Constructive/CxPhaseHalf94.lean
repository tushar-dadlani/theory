/-
  TDLean.Constructive.CxPhaseHalf94 -- **the certified phase `B(94)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `79.763928222656`.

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


abbrev t94p : Q := ⟨94, 1, by decide⟩

/-- The phase datum at `t = 94`. -/
def ph94 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨35345, 16, by decide⟩, dy 9309119894141173677143629, dy 9309119894141176094995269, ⟨1, 188, by decide⟩, ⟨1607598960491466756469, 302231454903657293676544, by decide⟩, 46⟩

theorem ph94_ok : phOK t94p ph94 && decide (Q.Le ⟨398801, 5000, by decide⟩ (phBox t94p ph94).1) && decide (Q.Le (phBox t94p ph94).2 ⟨797677, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(94) ∈ [79.76020, 79.76770]`.** -/
theorem phase_half94 : R.Le (R.ofQ ⟨398801, 5000, by decide⟩) (phE (R.ofQ t94p)).im ∧ R.Le (phE (R.ofQ t94p)).im (R.ofQ ⟨797677, 10000, by decide⟩) := by
  have h := ph94_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
