/-
  TDLean.Constructive.CxPhaseHalf22125 -- **the certified phase `B(885/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `282.964817432826`.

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


abbrev t22125p : Q := ⟨885, 4, by decide⟩

/-- The phase datum at `t = 885/4`. -/
def ph22125 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨783229, 64, by decide⟩, dy 11378769244460542369382757, dy 11378769244460544787234397, ⟨2, 885, by decide⟩, ⟨170751943727434784347, 75557863725914323419136, by decide⟩, 109⟩

theorem ph22125_ok : phOK t22125p ph22125 && decide (Q.Le ⟨2829631, 10000, by decide⟩ (phBox t22125p ph22125).1) && decide (Q.Le (phBox t22125p ph22125).2 ⟨565933, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(885/4) ∈ [282.96310, 282.96650]`.** -/
theorem phase_half22125 : R.Le (R.ofQ ⟨2829631, 10000, by decide⟩) (phE (R.ofQ t22125p)).im ∧ R.Le (phE (R.ofQ t22125p)).im (R.ofQ ⟨565933, 2000, by decide⟩) := by
  have h := ph22125_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
