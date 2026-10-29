/-
  TDLean.Constructive.CxPhaseHalf92 -- **the certified phase `B(92)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `77.069268427796`.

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


abbrev t92p : Q := ⟨92, 1, by decide⟩

/-- The phase datum at `t = 92`. -/
def ph92 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨33857, 16, by decide⟩, dy 9257122583869921849040195, dy 9257122583869924266891835, ⟨1, 184, by decide⟩, dy 6570184332611569848265, 45⟩

theorem ph92_ok : phOK t92p ph92 && decide (Q.Le ⟨154131, 2000, by decide⟩ (phBox t92p ph92).1) && decide (Q.Le (phBox t92p ph92).2 ⟨770731, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(92) ∈ [77.06550, 77.07310]`.** -/
theorem phase_half92 : R.Le (R.ofQ ⟨154131, 2000, by decide⟩) (phE (R.ofQ t92p)).im ∧ R.Le (phE (R.ofQ t92p)).im (R.ofQ ⟨770731, 10000, by decide⟩) := by
  have h := ph92_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
