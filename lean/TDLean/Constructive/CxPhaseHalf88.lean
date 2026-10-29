/-
  TDLean.Constructive.CxPhaseHalf88 -- **the certified phase `B(88)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `71.745660488400`.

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


abbrev t88p : Q := ⟨88, 1, by decide⟩

/-- The phase datum at `t = 88`. -/
def ph88 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨30977, 16, by decide⟩, ⟨1143706017089481364867165, 151115727451828646838272, by decide⟩, dy 9149648136715853336788961, ⟨1, 176, by decide⟩, dy 6868822787457689546903, 43⟩

theorem ph88_ok : phOK t88p ph88 && decide (Q.Le ⟨717417, 10000, by decide⟩ (phBox t88p ph88).1) && decide (Q.Le (phBox t88p ph88).2 ⟨89687, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(88) ∈ [71.74170, 71.74960]`.** -/
theorem phase_half88 : R.Le (R.ofQ ⟨717417, 10000, by decide⟩) (phE (R.ofQ t88p)).im ∧ R.Le (phE (R.ofQ t88p)).im (R.ofQ ⟨89687, 1250, by decide⟩) := by
  have h := ph88_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
