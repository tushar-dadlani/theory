/-
  TDLean.Constructive.CxPhaseHalf535 -- **the certified phase `B(107/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `30.154078187589`.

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


abbrev t535p : Q := ⟨107, 2, by decide⟩

/-- The phase datum at `t = 107/2`. -/
def ph535 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨5725, 8, by decide⟩, ⟨993307293925669295645143, 151115727451828646838272, by decide⟩, dy 7946458351405356783012785, ⟨1, 107, by decide⟩, dy 11298043215309029720071, 25⟩

theorem ph535_ok : phOK t535p ph535 && decide (Q.Le ⟨150737, 5000, by decide⟩ (phBox t535p ph535).1) && decide (Q.Le (phBox t535p ph535).2 ⟨37701, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(107/2) ∈ [30.14740, 30.16080]`.** -/
theorem phase_half535 : R.Le (R.ofQ ⟨150737, 5000, by decide⟩) (phE (R.ofQ t535p)).im ∧ R.Le (phE (R.ofQ t535p)).im (R.ofQ ⟨37701, 1250, by decide⟩) := by
  have h := ph535_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
