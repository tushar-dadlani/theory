/-
  TDLean.Constructive.CxPhaseHalf1345 -- **the certified phase `B(269/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `138.391654632393`.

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


abbrev t1345p : Q := ⟨269, 2, by decide⟩

/-- The phase datum at `t = 269/2`. -/
def ph1345 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨36181, 8, by decide⟩, ⟨5087672346725719810733537, 604462909807314587353088, by decide⟩, dy 10175344693451442039318715, ⟨1, 269, by decide⟩, dy 4494127326037697392315, 66⟩

theorem ph1345_ok : phOK t1345p ph1345 && decide (Q.Le ⟨138389, 1000, by decide⟩ (phBox t1345p ph1345).1) && decide (Q.Le (phBox t1345p ph1345).2 ⟨1383943, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(269/2) ∈ [138.38900, 138.39430]`.** -/
theorem phase_half1345 : R.Le (R.ofQ ⟨138389, 1000, by decide⟩) (phE (R.ofQ t1345p)).im ∧ R.Le (phE (R.ofQ t1345p)).im (R.ofQ ⟨1383943, 10000, by decide⟩) := by
  have h := ph1345_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
