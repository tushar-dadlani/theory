/-
  TDLean.Constructive.CxPhaseHalf73 -- **the certified phase `B(73)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `52.629126042569`.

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


abbrev t73p : Q := ⟨73, 1, by decide⟩

/-- The phase datum at `t = 73`. -/
def ph73 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨21317, 16, by decide⟩, ⟨1087228007403913085287555, 151115727451828646838272, by decide⟩, ⟨543614003701956693759505, 75557863725914323419136, by decide⟩, ⟨1, 146, by decide⟩, ⟨4140092175755613860359, 604462909807314587353088, by decide⟩, 35⟩

theorem ph73_ok : phOK t73p ph73 && decide (Q.Le ⟨526243, 10000, by decide⟩ (phBox t73p ph73).1) && decide (Q.Le (phBox t73p ph73).2 ⟨26317, 500, by decide⟩) = true := by
  decide +kernel

/-- **`B(73) ∈ [52.62430, 52.63400]`.** -/
theorem phase_half73 : R.Le (R.ofQ ⟨526243, 10000, by decide⟩) (phE (R.ofQ t73p)).im ∧ R.Le (phE (R.ofQ t73p)).im (R.ofQ ⟨26317, 500, by decide⟩) := by
  have h := ph73_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
