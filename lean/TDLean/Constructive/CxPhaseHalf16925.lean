/-
  TDLean.Constructive.CxPhaseHalf16925 -- **the certified phase `B(677/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `193.695833158737`.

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


abbrev t16925p : Q := ⟨677, 4, by decide⟩

/-- The phase datum at `t = 677/4`. -/
def ph16925 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨458333, 64, by decide⟩, ⟨670686973850964358140437, 75557863725914323419136, by decide⟩, ⟨1341373947701929018512329, 151115727451828646838272, by decide⟩, ⟨2, 677, by decide⟩, dy 3571410052362430336529, 83⟩

theorem ph16925_ok : phOK t16925p ph16925 && decide (Q.Le ⟨1936937, 10000, by decide⟩ (phBox t16925p ph16925).1) && decide (Q.Le (phBox t16925p ph16925).2 ⟨96849, 500, by decide⟩) = true := by
  decide +kernel

/-- **`B(677/4) ∈ [193.69370, 193.69800]`.** -/
theorem phase_half16925 : R.Le (R.ofQ ⟨1936937, 10000, by decide⟩) (phE (R.ofQ t16925p)).im ∧ R.Le (phE (R.ofQ t16925p)).im (R.ofQ ⟨96849, 500, by decide⟩) := by
  have h := ph16925_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
