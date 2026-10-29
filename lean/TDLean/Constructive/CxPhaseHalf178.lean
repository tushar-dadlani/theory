/-
  TDLean.Constructive.CxPhaseHalf178 -- **the certified phase `B(178)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `208.216031351419`.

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


abbrev t178p : Q := ⟨178, 1, by decide⟩

/-- The phase datum at `t = 178`. -/
def ph178 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨126737, 16, by decide⟩, dy 10852866343353186068675471, dy 10852866343353188486527111, ⟨1, 356, by decide⟩, dy 3395850112321300064183, 88⟩

theorem ph178_ok : phOK t178p ph178 && decide (Q.Le ⟨104107, 500, by decide⟩ (phBox t178p ph178).1) && decide (Q.Le (phBox t178p ph178).2 ⟨2082181, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(178) ∈ [208.21400, 208.21810]`.** -/
theorem phase_half178 : R.Le (R.ofQ ⟨104107, 500, by decide⟩) (phE (R.ofQ t178p)).im ∧ R.Le (phE (R.ofQ t178p)).im (R.ofQ ⟨2082181, 10000, by decide⟩) := by
  have h := ph178_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
