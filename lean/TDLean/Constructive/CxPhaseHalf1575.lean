/-
  TDLean.Constructive.CxPhaseHalf1575 -- **the certified phase `B(315/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `174.555427248513`.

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


abbrev t1575p : Q := ⟨315, 2, by decide⟩

/-- The phase datum at `t = 315/2`. -/
def ph1575 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨49613, 8, by decide⟩, dy 10557025274702266818206707, ⟨2639256318675567309014587, 302231454903657293676544, by decide⟩, ⟨1, 315, by decide⟩, dy 3837846852101407936545, 77⟩

theorem ph1575_ok : phOK t1575p ph1575 && decide (Q.Le ⟨1745531, 10000, by decide⟩ (phBox t1575p ph1575).1) && decide (Q.Le (phBox t1575p ph1575).2 ⟨1745577, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(315/2) ∈ [174.55310, 174.55770]`.** -/
theorem phase_half1575 : R.Le (R.ofQ ⟨1745531, 10000, by decide⟩) (phE (R.ofQ t1575p)).im ∧ R.Le (phE (R.ofQ t1575p)).im (R.ofQ ⟨1745577, 10000, by decide⟩) := by
  have h := ph1575_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
