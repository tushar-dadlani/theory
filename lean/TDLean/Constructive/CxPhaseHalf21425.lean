/-
  TDLean.Constructive.CxPhaseHalf21425 -- **the certified phase `B(857/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `270.555848918023`.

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


abbrev t21425p : Q := ⟨857, 4, by decide⟩

/-- The phase datum at `t = 857/4`. -/
def ph21425 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨734453, 64, by decide⟩, dy 11301036385788721909085333, dy 11301036385788724326936973, ⟨2, 857, by decide⟩, dy 2821292006800011902103, 106⟩

theorem ph21425_ok : phOK t21425p ph21425 && decide (Q.Le ⟨2705541, 10000, by decide⟩ (phBox t21425p ph21425).1) && decide (Q.Le (phBox t21425p ph21425).2 ⟨338197, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(857/4) ∈ [270.55410, 270.55760]`.** -/
theorem phase_half21425 : R.Le (R.ofQ ⟨2705541, 10000, by decide⟩) (phE (R.ofQ t21425p)).im ∧ R.Le (phE (R.ofQ t21425p)).im (R.ofQ ⟨338197, 1250, by decide⟩) := by
  have h := ph21425_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
